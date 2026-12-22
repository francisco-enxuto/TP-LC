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
    # Trabalho Prático 4 — Exercício 2: Sincronização de relógios numa rede de sensores

    ## Contexto

    Numa rede de sensores, as medições só podem ser comparadas se os
    relógios dos nós estiverem sincronizados. Os relógios locais **derivam**:
    cada um avança a uma taxa ligeiramente diferente da do tempo real. Para
    corrigir a deriva, um nó **mestre** difunde periodicamente o seu relógio
    e os sensores acertam o seu.

    O canal tem atrasos variáveis e pode perder mensagens. Um sensor que
    perca demasiadas mensagens seguidas deixa de ser fiável e tem de parar
    de recolher amostras até voltar a sincronizar.

    Este exercício usa o protocolo para aplicar as técnicas do
    **Capítulo 5** a um **sistema de autómatos híbridos sincronizados**:
    composição paralela por rótulos, codificação como FOTS, BMC e
    invariantes indutivos. O sincronismo aparece em dois níveis: na
    composição dos autómatos e no próprio problema físico.

    ## O sistema

    O mestre mantém o tempo de referência $T$ e difunde de $P$ em $P$
    unidades de tempo uma mensagem com o seu relógio. Cada sensor $i$ tem
    um relógio local $c_i$ que deriva:

    $$\dot c_i \in [1-\rho,\ 1+\rho]$$

    O canal entrega a mensagem com atraso $d \in [d_{min}, d_{max}]$. Ao
    recebê-la, o sensor acerta o relógio para o carimbo da mensagem mais
    $d_{min}$. Na entrega, cada sensor pode receber a mensagem ou perdê-la.

    **Componentes.**

    | componente | modos | variáveis | comportamento |
    |---|---|---|---|
    | **Mestre** | — | relógio $x$, invariante $x \le P$ | `envia` quando $x = P$; $x := 0$ |
    | **Canal** | LIVRE, TRÂNSITO | temporizador $y$; em TRÂNSITO, $y \le d_{max}$ | `envia`: LIVRE → TRÂNSITO, $y := 0$; `entrega` (só com $y \ge d_{min}$): TRÂNSITO → LIVRE |
    | **Sensor$_i$** ($i=1,2$) | SINC, DESSINC | relógio $c_i$, contador de perdas $f_i$ | na `entrega`, recebe ($c_i :=$ carimbo $+\,d_{min}$, $f_i := 0$, SINC) ou perde ($f_i := f_i + 1$; DESSINC quando $f_i = K$) |

    **Sincronização.** O sistema é a composição paralela
    Mestre ∥ Canal ∥ Sensor$_1$ ∥ Sensor$_2$. As transições com o mesmo
    rótulo disparam em simultâneo em todos os componentes que o têm no
    alfabeto:

    | rótulo | participantes |
    |---|---|
    | `envia` | Mestre, Canal |
    | `entrega` | Canal, Sensor$_1$, Sensor$_2$ |
    | `tempo(τ)`, $\tau > 0$ | todos, com o mesmo $\tau$ |

    **Estado inicial.** Todos os relógios valem $0$, o canal está LIVRE e
    os sensores estão em SINC com $f_i = 0$.

    **Parâmetros.**

    | $P$ | $\rho$ | $d_{min}$ | $d_{max}$ | $K$ |
    |---|---|---|---|---|
    | 10 | 0,01 | 0,1 | 0,5 | 3 |

    **Propriedade de segurança.** Para um dado $\delta$:

    $$\varphi_\delta \;\equiv\; (\text{Sensor}_1 \text{ e Sensor}_2 \text{ em SINC}) \rightarrow |c_1 - c_2| \le \delta$$
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Pretende-se

    1. Desenhar cada componente como autómato híbrido e definir a
       composição por rótulos.
    2. Codificar o sistema composto como FOTS em pySMT. Cada estado tem uma
       variável com o rótulo do passo e cada componente contribui com a sua
       relação local para esse rótulo.
    3. Verificar $\varphi_\delta$ por BMC com $\delta = 0{,}5$ e $\delta = 1$.
       Interpretar o contraexemplo obtido com $\delta = 0{,}5$.
    4. Por pesquisa binária sobre $\delta$, estimar o maior desvio
       alcançável. Compará-lo com um majorante analítico em função de $P$,
       $\rho$, $d_{min}$, $d_{max}$ e $K$.
    5. Provar $\varphi_\delta$, para o $\delta$ do majorante, para qualquer
       número de passos, com um invariante indutivo.
    6. Mostrar que, se o canal deixar de perder mensagens, um sensor em
       DESSINC volta a SINC em no máximo $P + d_{max}$ unidades de tempo, e
       que o limite $P$ não chega.
    7. Com $\delta = 1$ fixo, mostrar que $P = 12$ viola a especificação e
       explicar o contraexemplo.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Requisitos obrigatórios

    O teu notebook tem de expor os elementos seguintes, com o comportamento
    indicado. Os nomes são sugestões que facilitam a correção; podes usar
    outros, desde que documentes a correspondência.

    ### Componentes e composição (R1, alíneas 1 e 2)

    - Uma função por componente (`mestre`, `canal`, `sensor(i)`) que, dados
      os estados $\mathsf{X}$ e $\mathsf{X}'$, devolve um dicionário
      **rótulo → relação de transição local**.
    - Uma função `compoe(componentes)` que constrói a relação de transição
      global: para cada rótulo, a conjunção das relações dos componentes que
      o têm no alfabeto, e a preservação das variáveis dos restantes.
    - Uma função `cria_sistema(P)` que devolve
      $\langle \mathsf{X}, \mathsf{I}, \mathsf{T}\rangle$ para os parâmetros
      `P`, com acesso às cópias $\mathsf{X}_0,\dots,\mathsf{X}_k$.

    ### `bmc(S, prop, K)` — verificação limitada (R2, alíneas 3 e 7)

    Devolve o primeiro $k \le K$ em que existe um traço que viola `prop`,
    com esse traço, ou `None`. O traço deve indicar, em cada passo, o
    rótulo (com $\tau$ nas transições `tempo` e, nas `entrega`, quem
    recebeu e quem perdeu) e os valores de $x$, $y$, $c_i$ e $f_i$.

    ### `maior_desvio(S, k)` — pesquisa binária (R3, alínea 4)

    Devolve o menor $\delta$, com uma precisão escolhida por ti, para o
    qual o BMC até $k$ transições não encontra violação. O notebook
    compara-o com o majorante analítico deduzido à mão.

    ### `e_invariante(S, inv, prop)` (R4, alíneas 5 e 6)

    Verifica $\mathsf{I}\rightarrow\mathsf{inv}$,
    $\mathsf{inv}\land\mathsf{T}\rightarrow\mathsf{inv}'$ e
    $\mathsf{inv}\rightarrow\mathsf{prop}$. Usa-a para os invariantes das
    alíneas 5 e 6.

    ### Recuperação (R5, alínea 6)

    A propriedade de recuperação formulada como **segurança**, com um
    relógio auxiliar $w$, e o contraexemplo para o limite $P$.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Notas técnicas

    - **Desvio em vez de relógio absoluto.** O tempo real $T$ e os relógios
      $c_i$ crescem sem limite, o que impede as provas indutivas. Usa o
      desvio $e_i = c_i - T$. A deriva passa a
      $\dot e_i \in [-\rho, \rho]$ e a receção faz $e_i := d_{min} - y$.
    - **Deriva com $\tau$ variável.** Num passo `tempo(τ)`, a condição
      $e_i - \rho\tau \le e_i' \le e_i + \rho\tau$ é linear, porque $\rho$ é
      uma constante.
    - **Vivacidade e passos.** Como $\tau$ pode ser arbitrariamente pequeno,
      não há limite para o número de transições até à recuperação. A
      propriedade tem de ser medida em **tempo**, com o relógio $w$.
    - **Constantes exatas.** Escreve os parâmetros como racionais exatos,
      por exemplo `Real(Fraction("0.01"))`.
    - **Custo.** O pior caso exige $K$ períodos com perdas, cerca de 4
      transições por período. Conta com BMC até cerca de 16 transições e com
      minutos para a pesquisa binária.
    - **Invariante.** Observa que $x$ e $y$ são postos a zero no mesmo
      `envia`. Procura um majorante do tempo desde a última receção de cada
      sensor, escrito com $f_i$, $x$ e o modo do canal.

    ## Como testar/validar

    O notebook tem de verificar automaticamente:

    - que os traços devolvidos pelo BMC são traços do FOTS e que, em cada
      passo, só os componentes que têm o rótulo no alfabeto mudam de estado;
    - que todo o invariante usado passa em `e_invariante`;
    - que o maior desvio estimado na alínea 4 não excede o majorante
      analítico;
    - que, com $P = 12$, o BMC encontra uma violação de $\varphi_1$.

    ## O que é deixado ao teu critério

    Desde que justificadas no notebook, ficam ao teu critério:

    - a representação dos rótulos e dos modos;
    - a forma de representar a escolha receber/perder em cada `entrega`;
    - a precisão da pesquisa binária e o limite de transições do BMC;
    - a forma de apresentar os traços e os invariantes.

    ## Extensões opcionais (bónus)

    - **$N$ sensores.** Generaliza a composição a $N$ sensores e estuda o
      custo do BMC em função de $N$.
    - **Mestre com deriva.** Dá também deriva ao relógio do mestre e
      discute o que muda no majorante.
    - **Compensação do atraso.** Acerta o relógio com o carimbo mais
      $(d_{min}+d_{max})/2$ em vez de $d_{min}$. Calcula o novo majorante e
      verifica-o.
    """)
    return


if __name__ == "__main__":
    app.run()
