# /// script
# requires-python = ">=3.14"
# dependencies = [
#     "marimo>=0.24.2",
# ]
# ///

import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo

    return (mo,)


@app.cell
def _(mo):
    mo.md(r"""
    # Trabalho Prático 4 — Exercício 1: Pâncreas artificial

    ## Contexto

    Um **pâncreas artificial** é uma bomba de insulina controlada por um
    sensor contínuo de glicose. Num doente com diabetes tipo 1, o controlador
    tem de manter a glicemia num intervalo seguro: insulina a menos provoca
    **hiperglicemia**, insulina a mais provoca **hipoglicemia**, que é o risco
    mais grave a curto prazo.

    A dificuldade está no atraso: a insulina já injetada continua a atuar
    depois de a infusão parar. Um controlador que só olhe para a glicose
    atual suspende a infusão tarde demais. Por isso decide com base na
    **glicose prevista**, isto é, o valor para onde a glicose tende se a
    infusão parar.

    Este exercício usa o controlador para aplicar as técnicas do
    **Capítulo 5** a um único **autómato híbrido**: modelação, codificação
    como FOTS, BMC, $k$-indução e invariantes indutivos.

    ## O sistema

    O controlador lê o sensor de $\Delta$ em $\Delta$ minutos e escolhe a
    taxa de infusão $u$. As variáveis contínuas são:

    | variável | significado |
    |---|---|
    | $G$ | glicose (mg/dL) |
    | $I$ | insulina ativa (U) |
    | $t$ | relógio do modo (min) |

    A entrada de glicose $r \in [0, r_{max}]$ (refeições, produção hepática)
    é **não determinista** e é escolhida em cada passo. Entre leituras, a
    dinâmica é aproximada pelo método de Euler:

    $$G' = G + \Delta\,(r - a\,I) \qquad I' = I + \Delta\,(u - b\,I) \qquad t' = t + \Delta$$

    A **glicose prevista** é $G_p = G - \frac{a}{b}\,I$.

    **Modos e transições.** As transições discretas são **urgentes**: se
    uma guarda está ativa, o tempo não pode avançar.

    | modo | infusão $u$ | sai para | guarda | reset |
    |---|---|---|---|---|
    | BASAL | $u_b$ | SUSP | $G_p < L_s$ | $t := 0$ |
    | BASAL | $u_b$ | BOLUS | $G > 180 \land G_p \ge L_s$ | $t := 0$ |
    | BOLUS | $u_B$ | SUSP | $G_p < L_s$ | $t := 0$ |
    | BOLUS | $u_B$ | BASAL | $t \ge T_B \lor G \le 140$ | — |
    | SUSP | $0$ | BASAL | $G > 100 \land t \ge T_S$ | — |
    | qualquer | — | ALARME | $G < 50 \lor G > 300$ | — |

    O modo ALARME é absorvente.

    **Estado inicial.** Modo BASAL, $t = 0$, $G \in [100, 180]$ e
    $I \in [0, 20]$.

    **Parâmetros.**

    | $\Delta$ | $a$ | $b$ | $u_b$ | $u_B$ | $r_{max}$ | $L_s$ | $T_B$ | $T_S$ |
    |---|---|---|---|---|---|---|---|---|
    | 10 min | 0,02 | 0,05 /min | 1 U/min | 3 U/min | 1,2 mg/dL/min | 90 mg/dL | 30 min | 30 min |
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Pretende-se

    1. Desenhar o autómato híbrido: modos, invariantes, fluxos, guardas e
       resets.
    2. Codificar o autómato como FOTS em pySMT. A relação de transição tem
       dois tipos de transições: **não temporizadas** (mudança de modo) e
       **temporizadas** (um passo de Euler). A codificação tem de garantir a
       urgência das transições discretas.
    3. Usar BMC para mostrar que, em todos os traços com até 20 transições,
       nunca há hipoglicemia ($G \ge 70$) e o modo ALARME é inalcançável.
    4. Tentar provar $G \ge 70$ por $k$-indução e explicar porque falha.
       Encontrar depois um **invariante indutivo** mais forte que prove as
       duas propriedades da alínea 3 para qualquer número de passos.
    5. Após uma refeição, o doente está em BOLUS com $G = 210$, $I = 0$ e
       $t = 0$, e a partir daí $r \le 0{,}5$. Determinar durante quanto
       tempo, no pior caso, se mantém $G > 180$.
    6. Repetir a verificação com $L_s = 72$. Apresentar e interpretar o
       contraexemplo. Deduzir uma relação entre $L_s$, $\Delta$, $a$, $b$ e
       $u_B$ que garanta a segurança.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Requisitos obrigatórios

    O teu notebook tem de expor os elementos seguintes, com o comportamento
    indicado. Os nomes são sugestões que facilitam a correção; podes usar
    outros, desde que documentes a correspondência.

    ### `cria_modelo(P)` — o FOTS (R1, alíneas 1 e 2)

    Uma função que recebe um dicionário de parâmetros e devolve o FOTS
    $\langle \mathsf{X}, \mathsf{I}, \mathsf{T}\rangle$. O resultado deve
    dar acesso a:

    - uma função que cria a $i$-ésima cópia das variáveis de estado
      $\mathsf{X}_i$ (modo, $G$, $I$, $t$ e a entrada $r$ do passo);
    - o predicado inicial $\mathsf{I}(\mathsf{X})$;
    - a relação de transição $\mathsf{T}(\mathsf{X},\mathsf{X}')$, como
      disjunção das transições não temporizadas e temporizadas.

    Mudar um parâmetro (alínea 6) tem de exigir apenas uma nova chamada a
    `cria_modelo`.

    ### `bmc(modelo, prop, K)` — verificação limitada (R2, alínea 3)

    Devolve o primeiro $k \le K$ em que existe um traço que viola `prop`,
    com esse traço, ou `None`. O traço deve ser apresentado de forma
    legível: em cada passo, o modo e os valores de $G$, $I$, $t$ e $r$.

    ### `k_inducao(modelo, prop, k)` e `e_invariante(modelo, inv)` (R3, alínea 4)

    - `k_inducao` devolve o resultado do caso base e do passo indutivo.
      Quando o passo indutivo falha, devolve o contraexemplo de indução.
    - `e_invariante` verifica três condições de validade:
      $\mathsf{I}\rightarrow\mathsf{inv}$,
      $\mathsf{inv}\land\mathsf{T}\rightarrow\mathsf{inv}'$ e
      $\mathsf{inv}\rightarrow\mathsf{prop}$.

    ### Vivacidade limitada (R4, alínea 5)

    Uma função que, a partir do estado pós-refeição, calcula o comprimento
    do traço mais longo em que $G > 180$ em todos os estados, e o número de
    transições temporizadas nesse traço.

    ### Contraexemplo (R5, alínea 6)

    O traço de erro com $L_s = 72$, apresentado como na R2, e a relação
    pedida, justificada.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Notas técnicas

    - **Constantes exatas.** Escreve os parâmetros como racionais exatos,
      por exemplo `Real(Fraction("0.02"))`. Com `Real(0.02)` o *solver*
      recebe a expansão binária do *float*. O BMC fica muito mais lento e as
      provas indutivas podem falhar por erros de arredondamento.
    - **Urgência.** Uma forma de a garantir é exigir, na transição
      temporizada, que nenhuma guarda esteja ativa no estado de partida.
    - **Custo do BMC.** Cresce exponencialmente com o número de transições:
      20 transições demoram segundos, 30 já demoram vários minutos. É isso
      que motiva a prova indutiva da alínea 4.
    - **Invariante.** Estuda a evolução de $G_p$ em cada modo. Escreve
      $G_p'$ em função de $G_p$, $r$ e $u$.

    ## Como testar/validar

    O notebook tem de verificar automaticamente:

    - que os traços devolvidos pelo BMC são de facto traços do FOTS:
      começam num estado inicial e cada passo satisfaz $\mathsf{T}$;
    - que, em cada traço, nenhuma transição temporizada parte de um estado
      com uma guarda ativa;
    - que o invariante da alínea 4 passa em `e_invariante` para as duas
      propriedades;
    - que, com $L_s = 72$, o invariante deixa de ser válido e o BMC encontra
      uma violação.

    ## O que é deixado ao teu critério

    Desde que justificadas no notebook, ficam ao teu critério:

    - a representação dos modos (inteiros, booleanos, …);
    - a forma de codificar as transições discretas, desde que respeite a
      urgência;
    - o BMC incremental (`push`/`pop`) ou não incremental;
    - a forma de apresentar os traços e os invariantes.

    ## Extensões opcionais (bónus)

    - **Período de amostragem.** Estuda como a segurança depende de
      $\Delta$ e determina o maior $\Delta$ seguro para os restantes
      parâmetros.
    - **Controlador ingénuo.** Substitui $G_p$ por $G$ nas guardas de
      suspensão. Mostra que o sistema deixa de ser seguro e explica porquê.
    - **Hiperglicemia persistente.** Mostra que, com $r_{max} > \frac{a}{b}u_B$,
      o ALARME por hiperglicemia passa a ser alcançável e explica o
      significado clínico.
    """)
    return


if __name__ == "__main__":
    app.run()
