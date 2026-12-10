# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import math
    from z3 import (
        And, BV2Int, BitVec, BitVecVal, BoolSort, BoolVal,
        ForAll, Function, Implies, Int, IntVal, Not,
        Or, Solver, SolverFor, UGT, ULE, ULT,
        Var, ZeroExt, is_true, sat, simplify, substitute,
        substitute_funs, unsat,
    )
    import time


@app.cell
def _():
    TIMEOUT_MS = 30000            # timeout do Spacer por chamada
    VALORES_W = (2, 4, 6, 8)     
    return TIMEOUT_MS, VALORES_W


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 1. O programa executável e a sua validação (`run`, `menor_overflow`, `teste_w`)

    **`run(n, w)`** é a **semântica de referência**: executa o programa com variáveis de $w$ bits sem sinal.

    - Devolve `("ok", r)` se o ciclo termina sem erro.
    - Devolve `("overflow", r, s, t)` se, após atualizar `r` e `t`, a soma `s + t` excede $M$.
    - Não deixa a soma "dar a volta": testa `s + t > M` com inteiros de Python.

    **`menor_overflow(w)`** percorre $n = 0, 1, \dots, 2^w-1$ e devolve o menor $n$ que provoca *overflow* (ou `None`).

    **`teste_w(limit_w)`** faz dois testes para $w = 2, 4, \dots$ até `limit_w` (aqui 15, logo $w \le 14$):

    1. **Teste 1.** Sempre que não há *overflow*, `r == math.isqrt(n)`.
    2. **Teste 2.** Imprime `(w, menor n com overflow)`.

    Resultado da execução:

    | $w$ | 2 | 4 | 6 | 8 | 10 | 12 | 14 |
    |---|---|---|---|---|---|---|---|
    | menor $n$ com *overflow* | 1 | 9 | 49 | 225 | 961 | 3969 | 16129 |

    Estes valores são $(2^{w/2}-1)^2$ e servem de base à secção 6.

    ---
    """)
    return


@app.cell
def _():
    def run(n, w):
        """Executa o programa com variáveis de w bits sem sinal.
        Devolve ('ok', r) ou ('overflow', r_na_altura, s, t)."""
        M = 2**w - 1
        r, s, t = 0, 1, 1
        while s <= n:
            r, t = r + 1, t + 2
            if s + t > M:                      # overflow na soma s+t
                return ("overflow", r, s, t)
            s = s + t
        return ("ok", r)
    # assert r^2 <= n < (r+1)^2

    def menor_overflow(w):
        """Menor n em [0, 2^w) que provoca overflow (ou None)."""
        for n in range(2**w):
            if run(n, w)[0] == "overflow":
                return n
        return None

    def teste_w (limit_w):
        # Teste 1: sem overflow, r == isqrt(n)
        for w in range(2, limit_w+1, 2):                  # w par
            for n in range(2**w):
                res = run(n, w)
                if res[0] == "ok":
                    assert res[1] == math.isqrt(n), (w, n, res)

        # Teste 2: ver o menor n com overflow
        for w in range(2, limit_w+1, 2):
            print(w, menor_overflow(w))
    teste_w(15)
    return menor_overflow, run


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 2. R1 — O CFA (classe `CFA`)

    ### 2.1 Construção

    `CFA(w, B, kind)` descreve **uma única vez** o programa, parametrizado por:

    - `w` — largura (par);
    - `B` — limite dos *inputs* (`n < B`);
    - `kind` — `"int"` (inteiros matemáticos) ou `"bv"` (`BitVec` de $w$ bits).

    Os mesmos dados servem as alíneas 2, 3 e 4. O construtor verifica `w % 2 == 0` e, em `bv`, que `B <= 2**w` (para $n$ caber em $w$ bits). Define:

    | Atributo | Conteúdo |
    |---|---|
    | `locs` | `["system", "do", "body", "stop", "error"]` |
    | `init` | `"system"` |
    | `terminais` | `["stop", "error"]` |
    | `X`, `X_` | variáveis `n, r, s, t` (antes) e `n', r', s', t'` (depois) |
    | `V`, `V_` | os mesmos como listas ordenadas (argumentos dos predicados) |
    | `sw` | dicionário `{(origem, destino): guarda}` |
    | `T` | dicionário `{local: relação de transição}` |

    ### 2.2 Locais

    | Local | Significado | Transição $\mathsf{T}_\ell$ |
    |---|---|---|
    | `system` | arranque; o *input* é escolhido livremente | `havoc(n)`: `r, s, t` inalterados, `n'` livre |
    | `do` | teste da guarda do ciclo | identidade |
    | `body` | corpo do ciclo | `r'=r+1`, `t'=t+2`, `s'=s+t'` |
    | `stop` | fim normal (terminal) | identidade |
    | `error` | *overflow* (terminal) | identidade |

    O corpo é **um único local** (escolha permitida pelo enunciado). A ordem das atribuições está em `T_body`: `s' = s + t'`, isto é, `s` usa o `t` já atualizado.

    ### 2.3 Ramos e guardas

    | Ramo | Guarda $\mathsf{sw}_{\ell,\ell'}$ |
    |---|---|
    | `system → do` | $0 \le n < B \;\wedge\; r=0 \wedge s=1 \wedge t=1$ |
    | `do → stop` | $s > n$ |
    | `do → body` | $s \le n \;\wedge\; \neg\,\text{overflow}$ |
    | `do → error` | $s \le n \;\wedge\; \text{overflow}$ |
    | `body → do` | $\top$ |

    A guarda de `system → do` codifica a pré-condição `assume 0 <= n < B` e a inicialização. As guardas de `do` são **exaustivas e mutuamente exclusivas** (verificado na secção 4).

    ### 2.4 Codificação do *overflow*

    O método `overflow(S)` testa $s + t + 2 > M$ **sobre o estado antes de `body`**. Isto equivale a testar $s + t' > M$ depois de `t` ser atualizado. Evita-se assim ter de testar depois da transição.

    - Em `int` não há volta: a soma é exata.
    - Em `bv` os operandos são alargados com `ZeroExt` para $2w+2$ bits (`ext`, `ce`) **apenas dentro das fórmulas**. As variáveis do programa continuam com $w$ bits.

    **Porque $2w+2$ bits chegam:**

    | Expressão | Valor máximo | Cabe em $2w+2$ bits? |
    |---|---|---|
    | $s + t + 2$ | $< 2^{w+1} + 2$ | sim |
    | $r \cdot r$ | $\le (2^w-1)^2 < 2^{2w}$ | sim |
    | $(r+1)\cdot(r+1)$ | $\le 2^{2w}$ | sim |

    Logo nenhuma operação da pós-condição nem do teste de *overflow* dá a volta antes de ser detetada. (Alternativa permitida pelo enunciado: `BVAddNoOverflow`; optou-se por alargar bits, que serve também a pós-condição.)

    Os métodos `mk`, `c`, `ext`, `ce`, `le`, `lt`, `gt` concentram todos os `if kind == ...`. As guardas e relações de transição são escritas **uma só vez**, em termos destes métodos. Em `bv` as comparações são sem sinal (`ULE`, `ULT`, `UGT`).

    ### 2.5 Pós-condição `phi`

    $$\varphi(\mathsf{X}) \;\equiv\; r^2 \le n \;<\; (r+1)^2$$

    calculada sem perda (domínio alargado em `bv`).

    ### 2.6 `wp(l, Q)` — *weakest pre-condition*

    `Q` é uma função estado → fórmula. A função devolve $\mathsf{wp}_\ell(Q)$:

    | Local | $\mathsf{wp}_\ell(Q)$ |
    |---|---|
    | `do`, `stop`, `error` | $Q(\mathsf{X})$ |
    | `body` | $Q\big(n,\; r+1,\; s+t+2,\; t+2\big)$ |
    | `system` | $\forall n_0.\; Q(n_0, r, s, t)$ |

    O `body` substitui diretamente as atribuições, já com `s' = s + (t+2)`. O `system` quantifica universalmente o `n` livre do `havoc`. O `wp` é o da **relação de transição do local**, sem as guardas.

    **Verificação feita para esta documentação.** Com dois $Q$ arbitrário, $\mathsf{wp}_{body}(Q)(\mathsf{X}) \Leftrightarrow \forall\mathsf{X}'.\,(\mathsf{T}_{body}(\mathsf{X},\mathsf{X}')\to Q(\mathsf{X}'))$ é válida em `int` e em `bv` (Z3 devolve `unsat` para a negação nos dois sentidos).

    ---
    """)
    return


@app.cell
def _():
    NAMES = ["n", "r", "s", "t"]
    LOCS = ["system", "do", "body", "stop", "error"]


    class CFA:
        def __init__(self, w, B, kind="int"):
            assert kind in ("int", "bv") and w % 2 == 0
            if kind == "bv":
                assert B <= 2**w          # n tem de caber em w bits
            self.w, self.B, self.kind = w, B, kind
            self.M = 2**w - 1
            self.locs, self.init, self.terminais = LOCS, "system", ["stop", "error"]

            self.X = {v: self.mk(v) for v in NAMES}
            self.X_ = {v: self.mk(v + "'") for v in NAMES}
            self.V = self.vec(self.X)
            self.V_ = self.vec(self.X_)

            self.sw = {
                ("system", "do"): self.sw_system_do,
                ("do", "stop"): self.sw_do_stop,
                ("do", "body"): self.sw_do_body,
                ("do", "error"): self.sw_do_error,
                ("body", "do"): self.sw_body_do,
            }
            self.T = {
                "system": self.T_system,
                "do": self.T_identidade,
                "stop": self.T_identidade,
                "error": self.T_identidade,
                "body": self.T_body,
            }


        def mk(self, nome):                      # variável do programa: w bits em BitVec
            return Int(nome) if self.kind == "int" else BitVec(nome, self.w)

        def c(self, k):                          # constante do tipo das variáveis
            return IntVal(k) if self.kind == "int" else BitVecVal(k, self.w)

        def ext(self, v):                        # alarga sem perda (so dentro das formulas)
            return v if self.kind == "int" else ZeroExt(self.w + 2, v)

        def ce(self, k):                         # constante no domínio alargado
            return IntVal(k) if self.kind == "int" else BitVecVal(k, 2 * self.w + 2)

        def le(self, a, b):
            return a <= b if self.kind == "int" else ULE(a, b)

        def lt(self, a, b):
            return a < b if self.kind == "int" else ULT(a, b)

        def gt(self, a, b):
            return a > b if self.kind == "int" else UGT(a, b)

        def vec(self, S):
            return [S[v] for v in NAMES]

        #predicados auxiliares 
        def overflow(self, S):                   # s + t + 2 > M, calculado sem dar a volta
            soma = self.ext(S["s"]) + self.ext(S["t"]) + self.ce(2)
            return self.gt(soma, self.ce(self.M))

        def limite_n(self, n):                   # n < B (em BitVec, B = 2^w nao restringe)
            if self.kind == "bv" and self.B > self.M:
                return BoolVal(True)
            return self.lt(n, self.c(self.B))

        # guardas sw[(origem, destino)](S) 
        def sw_system_do(self, S):
            return And(self.le(self.c(0), S["n"]), self.limite_n(S["n"]),
                          S["r"] == self.c(0), S["s"] == self.c(1), S["t"] == self.c(1))

        def sw_do_stop(self, S):
            return self.gt(S["s"], S["n"])

        def sw_do_body(self, S):
            return And(self.le(S["s"], S["n"]), Not(self.overflow(S)))

        def sw_do_error(self, S):
            return And(self.le(S["s"], S["n"]), self.overflow(S))

        def sw_body_do(self, S):
            return BoolVal(True)

        #relações de transição T[l](S, S_) 
        def T_identidade(self, S, S_):
            return And([S_[v] == S[v] for v in NAMES])

        def T_system(self, S, S_):               # havoc(n): n' livre
            return And(S_["r"] == S["r"], S_["s"] == S["s"], S_["t"] == S["t"])

        def T_body(self, S, S_):
            return And(S_["n"] == S["n"],
                          S_["r"] == S["r"] + self.c(1),
                          S_["t"] == S["t"] + self.c(2),
                          S_["s"] == S["s"] + S_["t"])   # s usa o t JÁ atualizado

        #  pós-condição r^2 <= n < (r+1)^2, sem perda
        def phi(self, S):
            r, n = self.ext(S["r"]), self.ext(S["n"])
            return And(self.le(r * r, n),
                          self.lt(n, (r + self.ce(1)) * (r + self.ce(1))))

        def ramos(self):
            return list(self.sw.keys())

        # weakest pre-condition; Q: dicionário -> fórmula 
        def wp(self, l, Q):
            S = self.X
            if l in ("do", "stop", "error"):
                return Q(S)
            if l == "body":
                return Q({"n": S["n"], "r": S["r"] + self.c(1),
                          "s": S["s"] + S["t"] + self.c(2), "t": S["t"] + self.c(2)})
            if l == "system":
                n0 = self.mk("n0")
                return ForAll(n0, Q({**S, "n": n0}))
            raise ValueError(l)

    return CFA, NAMES


@app.cell
def _(CFA):
    def testa_wp(cfa, Q):
            """Verifica wp_l(Q) ≡ ∀X'. T_l(X,X') → Q(X') em cada local.
            Devolve {local: Ture/False} (True sse a diferença é unsat)."""
            res = {}
            for l in cfa.locs:
                rhs = ForAll(cfa.V_, Implies(cfa.T[l](cfa.X, cfa.X_), Q(cfa.X_)))
                s = Solver()
                s.add(cfa.wp(l, Q) != rhs)
                res[l] = s.check() == unsat
            return res

    _linhas = []
    for _k in ("int", "bv"):
        _cfa = CFA(4, 9, _k)
        for _nome, _Q in (("phi", _cfa.phi),
                          ("s <= n", lambda S, c=_cfa: c.le(S["s"], S["n"]))):
            _linhas.append({"tipo": _k, "Q": _nome, **testa_wp(_cfa, _Q)})
    assert all(all(v for k, v in l.items() if k not in ("tipo", "Q")) for l in _linhas)
    mo.ui.table(_linhas, selection=None)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 3. R1 (cont.) — Apresentação do CFA: tabela e diagrama

    *(Blocos marcados `# LLM IN … # LLM out` no código; ver secção 8.)*

    **`mostra(cfa)`** imprime os parâmetros, os locais e as guardas simplificadas por Z3. Para $w=4$, $B=9$, `int`:

    ```
    system -> do    And(0 <= n, Not(9 <= n), 0 == r, 1 == s, 1 == t)
    do     -> stop  Not(s <= n)
    do     -> body  And(s <= n, s + t <= 13)
    do     -> error And(s <= n, Not(s + t <= 13))
    body   -> do    True
    ```

    O limiar `13 = M - 2 = 15 - 2` é a forma simplificada de $s+t+2 \le M$. Em `bv` a mesma guarda aparece como `Extract(9, 4, 2 + Concat(0,s) + Concat(0,t)) == 0`, isto é, "os bits acima de $w$ da soma alargada são zero" (soma em 10 bits $= 2w+2$).

    **`mermaid_cfa(cfa)`** gera o diagrama Mermaid (`flowchart LR`). Locais são retângulos com a relação $\mathsf{T}_\ell$, terminais têm cantos arredondados (`stop` verde, `error` vermelho) e cada seta leva a guarda, com $M$ e $B$ concretos. Os símbolos `<` e `>` são escritos como entidades `#lt;` e `#gt;`, e `'` como `#39;`, por limitações do Mermaid.
    """)
    return


@app.cell
def _(CFA):
    # LLM IN 
    def mostra(cfa):
        extra = f"  (contas internas em {2*cfa.w+2} bits)" if cfa.kind == "bv" else ""
        print(f"CFA  kind={cfa.kind}  w={cfa.w}  B={cfa.B}  M={cfa.M}{extra}")
        print("Locais:", cfa.locs)
        for (a, b), g in cfa.sw.items():
            print(f"  {a:7} -> {b:6} guarda: {simplify(g(cfa.X))}")

    mostra(CFA(4, 9, 'int'))
    mostra(CFA(4, 9, 'bv'))
    #LLM out 
    return


@app.cell
def _(CFA):
    # LLM IN
    def mermaid_cfa(cfa):
        """Gera o diagrama Mermaid do CFA (locais, T_l e guardas)."""
        M, B = cfa.M, cfa.B

        # texto de cada local: nome + relação de transição T_l
        nos = {
            'system': 'system<br/>havoc(n)',
            'do':     'do<br/>T = identidade',
            'body':   'body<br/>r#39; = r+1<br/>t#39; = t+2<br/>s#39; = s + t#39;',
            'stop':   'stop<br/>post: r² ≤ n #lt; (r+1)²',
            'error':  'error<br/>overflow',
        }

        # texto de cada guarda (#gt; e #lt; são as entidades > e < do Mermaid)
        guardas = {
            ('system', 'do'):  f'0 ≤ n #lt; B={B}, r=0, s=1, t=1',
            ('do', 'stop'):    's #gt; n',
            ('do', 'body'):    f's ≤ n ∧ s+t+2 ≤ M={M}',
            ('do', 'error'):   f's ≤ n ∧ s+t+2 #gt; M={M}',
            ('body', 'do'):    'True',
        }

        linhas = ["flowchart LR"]
        for l in cfa.locs:
            if l in cfa.terminais:
                forma = f'{l}(["{nos[l]}"])'      # terminais com cantos arredondados
            else:
                forma = f'{l}["{nos[l]}"]'
            linhas.append(f"    {forma}")
        for (a, b) in cfa.ramos():
            linhas.append(f'    {a} -->|"{guardas[(a, b)]}"| {b}')

        linhas += [
            "    classDef bom fill:#d4edda,stroke:#2e7d32,color:#000",
            "    classDef mau fill:#f8d7da,stroke:#c62828,color:#000",
            "    class stop bom",
            "    class error mau",
        ]
        return "\n".join(linhas)

    mo.vstack([mo.mermaid(mermaid_cfa(CFA(4, 9, 'int')))])
    # LLM out
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 4. Validação do CFA contra o programa (`passo`, `executa`)

    Antes de gerar CHCs, confirma-se que o CFA **significa o mesmo que o programa**.

    - **`passo(cfa, l, est)`** aplica $\mathsf{T}_\ell$ a um estado concreto, resolvendo-a com Z3 (`Solver`) com `X` fixado e lendo `X'` do modelo. No `system` devolve o estado sem alteração (o `n` já está escolhido).
    - **`executa(cfa, n)`** percorre o CFA a partir de `system`. Em cada local aplica $\mathsf{T}_\ell$ e escolhe o ramo cuja guarda, avaliada no estado novo, é verdadeira. **Exige exatamente um ramo ativo** (`assert len(ativos) == 1`). Isto prova, por teste, que as guardas são exaustivas e exclusivas. Devolve o traço `[(local, estado)]`.

    **Teste.** Para `kind ∈ {int, bv}`, $w \in \{4, 6\}$, $B = 2^w$ e **todo** $0 \le n < 2^w$:

    - se `run` devolve `ok`, o CFA termina em `stop` com `r == isqrt(n)`;
    - se `run` devolve `overflow`, o CFA termina em `error`.

    Resultado: `int coincide com o programa` e `bv coincide com o programa`.

    ---
    """)
    return


@app.cell
def _(CFA, run):
    def passo(cfa, l, est):
        """est: dict nome -> int. Devolve o estado seguinte (T determinística, exceto o havoc)."""
        if l == "system":
            return dict(est)
        sol = Solver()
        sol.add(cfa.T[l](cfa.X, cfa.X_))
        sol.add([cfa.X[v] == cfa.c(est[v]) for v in cfa.X])
        assert sol.check() == sat
        m = sol.model()
        return {v: m.eval(cfa.X_[v], model_completion=True).as_long() for v in cfa.X}

    def executa(cfa, n):
        """Traço [(local, estado)] do CFA a partir de n."""
        l, est = cfa.init, {"n": n, "r": 0, "s": 1, "t": 1}
        tr = [(l, dict(est))]
        while l not in cfa.terminais:
            est = passo(cfa, l, est)
            sub = [(cfa.X[v], cfa.c(est[v])) for v in est]
            ativos = [b for (a, b), g in cfa.sw.items()
                      if a == l and is_true(simplify(substitute(g(cfa.X), *sub)))]
            assert len(ativos) == 1, (l, est, ativos)
            l = ativos[0]
            tr.append((l, dict(est)))
        return tr

    for _kind in ("int", "bv"):
        for _w in (4, 6):
            _cfa = CFA(_w, 2**_w, _kind)          # B = 2^w: não restringe n
            for _n in range(2**_w):
                _loc, _est = executa(_cfa, _n)[-1]
                _res = run(_n, _w)
                if _res[0] == "ok":
                    assert _loc == "stop" and _est["r"] == _res[1] == math.isqrt(_n), (_kind, _w, _n)
                else:
                    assert _loc == "error", (_kind, _w, _n)
        print(_kind, "coincide com o programa")
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 5. R2 — Os dois sistemas de CHCs

    ### 5.1 `CHCs`

    Classe auxiliar. Guarda o CFA, a orientação e uma `Function` por local, de tipo $\text{sorts}(V) \to \text{Bool}$. Os predicados chamam-se `P_<local>` (pré) ou `Q_<local>` (pós). `add(nome, corpo)` acumula as cláusulas, e `p(l, vs)` aplica o predicado do local `l` a um vetor.

    ### 5.2 `chcs_pre(cfa)` — orientado às pré-condições

    $P_\ell(\mathsf{X})$ aproxima os estados à entrada de $\ell$, antes de aplicar $\mathsf{T}_\ell$.

    | Cláusula | Fórmula |
    |---|---|
    | `init→system` | $P_{system}(\mathsf{X})$ |
    | `a→b` (para cada ramo) | $\mathsf{T}_a(\mathsf{X},\mathsf{X}') \wedge \mathsf{sw}_{a,b}(\mathsf{X}') \wedge P_a(\mathsf{X}) \to P_b(\mathsf{X}')$ |
    | `stop→post` | $P_{stop}(\mathsf{X}) \to \varphi(\mathsf{X})$ |
    | `error→⊥` | $\neg P_{error}(\mathsf{X})$ |

    Primeiro aplica-se $\mathsf{T}_a$ e depois testa-se a guarda sobre o estado novo.

    ### 5.3 `chcs_pos(cfa)` — orientado às pós-condições

    $Q_\ell(\mathsf{X})$ aproxima os estados à saída de $\ell$, depois de aplicar $\mathsf{T}_\ell$.

    | Cláusula | Fórmula |
    |---|---|
    | `init→system` | $\mathsf{T}_{system}(\mathsf{X},\mathsf{X}') \to Q_{system}(\mathsf{X}')$ |
    | `a→b` (para cada ramo) | $\mathsf{T}_b(\mathsf{X},\mathsf{X}') \wedge \mathsf{sw}_{a,b}(\mathsf{X}) \wedge Q_a(\mathsf{X}) \to Q_b(\mathsf{X}')$ |
    | `stop→post` | $Q_{stop}(\mathsf{X}) \to \varphi(\mathsf{X})$ |
    | `error→⊥` | $\neg Q_{error}(\mathsf{X})$ |

    Aqui a guarda é testada **antes** e aplica-se a transição do **destino**.

    Os dois sistemas têm 8 cláusulas cada ($1 + 5$ ramos $+ 2$). Ambos incluem a pós-condição em `stop` e a inacessibilidade de `error`, como o enunciado pede.

    ### 5.4 `spacer(H, timeout)`

    Resolve o sistema com `SolverFor("HORN")` (Spacer), com `ForAll` sobre `V + V_` em cada cláusula. Devolve `dict(res, asserc, tempo)`:

    - `res` é `"sat"`, `"unsat"` ou `"unknown"` (este último sobretudo por *timeout*);
    - se `sat`, `asserc` tem **uma asserção por local**, extraída de `m[R[l]].else_value()` e reescrita em termos das variáveis `cfa.V` (substituindo `Var(i)`).

    **`resolve(H, timeout)`** chama `spacer` e, quando o resultado é `unsat`, acrescenta a chave `traço` com o contra-exemplo. O traço vem de BMC sobre o CFA (secção 5.6) e **não** da prova interna do Spacer, por ser mais fácil de ler e de validar contra o CFA (`valida_traco`). É esta função que `testa` e `prova_B` usam.

    ### 5.5 `verifica(H, asserc)` — validação do modelo

    Substitui cada predicado pela respetiva asserção (`substitute_funs`) e prova **cada CHC separadamente**: a cláusula é válida sse a sua negação é `unsat`. Devolve uma linha por CHC (`válida`, resposta do Z3, tempo).

    Esta função é usada com dois tipos de modelo:

    - o devolvido pelo Spacer (requisito do enunciado);
    - o **modelo candidato** (secção 5.7), quando o Spacer devolve `unknown`.

    Na secção 7 também valida o invariante do Spacer antes de este ser usado na prova de terminação.

    ### 5.6 `contraexemplo(cfa, max_passos=None)` — traço até `error`

    BMC (*bounded model checking*) sobre o próprio **CFA**, não sobre as CHCs. Introduz variáveis `n_d, r_d, s_d, t_d` e um contador de programa `pc_d` por passo. Cada passo é uma disjunção sobre os ramos, com $\mathsf{T}_l$ e $\mathsf{sw}_{l,m}$ sobre o estado depois da transição. Em cada profundidade pergunta, com `push/pop`, se se chega a `error` ou a `stop` com $\neg\varphi$. Se sim, devolve a lista de estados.

    Convenção do traço: o estado mostrado em cada local é o estado **à entrada** desse local (já depois da transição do anterior). Por isso o `n` só aparece escolhido a partir de `do`.

    Exemplo ($w=4$, $B=10$, `int`), o traço mais curto até `error`:

    ```
    system → do → body → do → body → do → error
    n=9 ;  (r,s,t): (0,1,1) → (1,4,3) → (2,9,5) → error
    ```

    **Limite de profundidade.** O traço mínimo até `error` tem $2\cdot 2^{w/2} - 2$ transições (6 para $w=4$, 30 para $w=8$, 62 para $w=10$). Por omissão, `max_passos = 2^{w/2+1} + 4`, que cobre sempre esse traço (verificado para $w=10$: `contraexemplo(CFA(10, 962, "int"))` encontra um traço de 62 transições).

    ### 5.7 `modelo_candidato(cfa, orient)` — invariante proposto

    Propõe uma asserção por local, quando o Spacer não converge (secções 6 e 7). O invariante do ciclo (`base`) é

    $$0 \le n < B \;\wedge\; r \ge 0 \;\wedge\; t = 2r+1 \;\wedge\; s = (r+1)^2 \;\wedge\; r^2 \le n$$

    | Local | `pre` | `pos` |
    |---|---|---|
    | `system` | $\top$ | $\top$ |
    | `do` | `base` | `base` |
    | `body` | `base` $\wedge\; s \le n \wedge \neg\text{overflow}$ | `base` |
    | `stop` | `base` $\wedge\; s > n$ | `base` $\wedge\; s > n$ |
    | `error` | $\bot$ | $\bot$ |

    A diferença em `body` é a orientação: em `pre` descreve o estado antes de `body` (já filtrado pela guarda); em `pos` descreve o estado depois de `body`, que reestabelece `base`, porque $r'^2 = (r+1)^2 = s \le n$.

    **Porque é um modelo.**

    - `base` é estabelecido por `system → do` e preservado por `body`: $s' = s + t + 2 = (r+1)^2 + 2r+3 = (r+2)^2 = (r'+1)^2$ e $t' = 2r'+1$.
    - Em `stop`, $s > n$ dá $n < (r+1)^2$, que com $r^2 \le n$ é $\varphi$.
    - `error` inacessível: com $s \le n < B \le (2^{w/2}-1)^2$ tem-se $(r+1)^2 < (2^{w/2}-1)^2$, logo $(r+2)^2 \le (2^{w/2}-1)^2 < 2^w$ e $s+t+2 \le M$. Isto é a secção 6.

    Isto é uma prova direta, sem pesquisa: o Z3 só verifica cada CHC. Necessário porque a aritmética não-linear é indecidível em `int` e o Spacer não converge em `bv` (secção 5.9).

    ### 5.8 `testa(w, B, kind)` — primeiro ensaio

    Para cada orientação corre `resolve`, imprime resultado e tempo, valida o modelo (se `sat`), obtém um traço (se `unsat`), e verifica o modelo candidato.

    | Caso | `pre` | `pos` | Traço |
    |---|---|---|---|
    | `bv`, $w=4$, $B=9$ (esperado: seguro) | `sat` ≈ 0.3 s, modelo válido | `sat` 0.3 s, modelo válido | — |
    | `bv`, $w=4$, $B=10$ (esperado: inseguro) | `unsat` 0.3 s | `unsat` 0.3 s | `system → do → body → do → body → do → error` |

    Tempos observados numa execução; variam. Em ambos os casos de $B=9$ o modelo candidato também é válido. Em $B=10$ **não** é, como esperado (não há modelo).

    ### 5.9 Limites encontrados (resultado da alínea 2)

    *Valores observados numa execução com `TIMEOUT_MS = 30000`; ver a nota de variabilidade na secção 0. A tabela `resultados_B` mostra a execução corrente.*

    - **$w \le 4$:** o Spacer resolve tudo em décimas de segundo, em `bv` e em `int`.
    - **$w = 6$, `bv`:** o caso seguro dá `unknown` ao fim de 30 s nos dois sistemas. O caso inseguro dá `unsat` (≈ 9 s).
    - **$w = 8$, `bv`:** `unknown` em tudo (seguro e inseguro) ao fim de 30 s.
    - **`int`:** $w=6$ seguro dá `sat` em `pos` (1.2 s) mas `unknown` em `pre` (30 s). Em $w=8$ só o caso inseguro `pos` termina (`unsat`, 13.4 s). A pós-condição $r^2 \le n < (r+1)^2$ é **não-linear**, e o Spacer não tem garantia de terminação em NIA.
    - **`bv`** é decidível, mas $2w+2$ bits com multiplicações levam o problema a um tamanho que excede o orçamento de tempo já em $w=6$.
    - **Conclusão:** a pesquisa do Spacer escala mal com $w$ e o resultado depende da orientação. A prova de segurança para $w \ge 6$ assenta no modelo candidato verificado (secção 6.4).

    ---
    """)
    return


@app.cell
def _():
    class CHCs:

        def __init__(self, cfa, orient):
            self.cfa, self.orient = cfa, orient
            letra = "P" if orient == "pre" else "Q"
            sorts = [v.sort() for v in cfa.V]
            self.R = {l: Function(f"{letra}_{l}", *sorts, BoolSort()) for l in cfa.locs}
            self.clausulas = []

        def p(self, l, vs):
            return self.R[l](*vs)

        def add(self, nome, corpo):
            self.clausulas.append((nome, corpo))


    def chcs_pre(cfa):
        # T_a(X,X') ∧ sw_{a,b}(X') ∧ P_a(X) → P_b(X').
        H, X, X_ = CHCs(cfa, "pre"), cfa.X, cfa.X_
        H.add("init→system", H.p("system", cfa.V))
        for (a, b), sw in cfa.sw.items():
            H.add(f"{a}→{b}", Implies(And(cfa.T[a](X, X_), sw(X_), H.p(a, cfa.V)),
                                         H.p(b, cfa.V_)))
        H.add("stop→post", Implies(H.p("stop", cfa.V), cfa.phi(X)))
        H.add("error→⊥", Not(H.p("error", cfa.V)))
        return H


    def chcs_pos(cfa):
        # T_b(X,X') ∧ sw_{a,b}(X) ∧ Q_a(X) → Q_b(X').
        H, X, X_ = CHCs(cfa, "pos"), cfa.X, cfa.X_
        H.add("init→system", Implies(cfa.T["system"](X, X_), H.p("system", cfa.V_)))
        for (a, b), sw in cfa.sw.items():
            H.add(f"{a}→{b}", Implies(And(cfa.T[b](X, X_), sw(X), H.p(a, cfa.V)),
                                         H.p(b, cfa.V_)))
        H.add("stop→post", Implies(H.p("stop", cfa.V), cfa.phi(X)))
        H.add("error→⊥", Not(H.p("error", cfa.V)))
        return H


    def spacer(H, timeout=5000):

        cfa, t0 = H.cfa, time.time()
        s = SolverFor("HORN")
        s.set("timeout", timeout)
        for _, c in H.clausulas:
            s.add(ForAll(cfa.V + cfa.V_, c))
        r = s.check()
        asserc = None
        if r == sat:
            m = s.model()
            # corpo da interpretação (usa Var(i) para o argumento i); passa-se a termos de cfa.V
            asserc = {}
            for l in cfa.locs:
                corpo = m[H.R[l]].else_value()
                asserc[l] = substitute(
                    corpo, *[(Var(i, v.sort()), v) for i, v in enumerate(cfa.V)])
        return dict(res=str(r), asserc=asserc, tempo=time.time() - t0)


    def verifica(H, asserc, timeout=60000):

        cfa = H.cfa
        subs = []
        for l in cfa.locs:
            corpo = substitute(asserc[l],
                                  *[(v, Var(i, v.sort())) for i, v in enumerate(cfa.V)])
            subs.append((H.R[l], corpo))
        linhas = []
        for nome, c in H.clausulas:
            s = Solver()
            s.set("timeout", timeout)
            s.add(Not(substitute_funs(c, *subs)))
            t0 = time.time()
            r = s.check()
            linhas.append({"CHC": nome, "válida": r == unsat,
                           "z3": str(r), "tempo (s)": round(time.time() - t0, 3)})
        return linhas

    return chcs_pos, chcs_pre, spacer, verifica


@app.cell
def _(CFA, NAMES, chcs_pos, chcs_pre, spacer, verifica):
    def contraexemplo(cfa, max_passos=None):
        """BMC sobre o CFA: execução que chega a error, ou a stop com ¬φ.
        O traço mínimo até error tem 2·2^(w/2) − 2 transições; por omissão usa-se um limite folgado."""
        if max_passos is None:
            max_passos = 2**(cfa.w // 2 + 1) + 4
        cod = {l: i for i, l in enumerate(cfa.locs)}

        def sub(f, A, B):
            return substitute(f, *[(cfa.X[n], A[n]) for n in NAMES],
                                 *[(cfa.X_[n], B[n]) for n in NAMES])

        St = [{n: cfa.mk(f"{n}_0") for n in NAMES}]
        pc = [Int("pc_0")]
        s = Solver()
        s.add(pc[0] == cod["system"])
        for d in range(1, max_passos + 1):
            St.append({n: cfa.mk(f"{n}_{d}") for n in NAMES})
            pc.append(Int(f"pc_{d}"))
            s.add(Or([And(pc[d - 1] == cod[l], pc[d] == cod[m],
                                sub(cfa.T[l](cfa.X, cfa.X_), St[d - 1], St[d]),
                                sub(cfa.sw[(l, m)](cfa.X_), St[d - 1], St[d]))
                         for (l, m) in cfa.ramos()]))
            mau = Or(pc[d] == cod["error"],
                        And(pc[d] == cod["stop"],
                               Not(sub(cfa.phi(cfa.X), St[d], St[d]))))
            s.push()
            s.add(mau)
            if s.check() == sat:
                m = s.model()
                return [{"local": cfa.locs[m.eval(pc[i]).as_long()],
                         **{n: m.eval(St[i][n], model_completion=True).as_long() for n in NAMES}}
                        for i in range(d + 1)]
            s.pop()
        return None

    def resolve(H, timeout=5000):
        """spacer + contra-exemplo: se o sistema é unsat, acrescenta o traço (BMC sobre o CFA)."""
        r = spacer(H, timeout=timeout)
        if r["res"] == "unsat":
            r["traço"] = contraexemplo(H.cfa)
        return r

    def modelo_candidato(cfa, orient):

        S = cfa.X # Uma asserção (sobre cfa.X) por local.
        n, r, s, t = [S[v] for v in NAMES]
        e, ce = cfa.ext, cfa.ce
        base = And(cfa.le(cfa.c(0), n), cfa.limite_n(n),
                      cfa.le(cfa.c(0), r),
                      e(t) == ce(2) * e(r) + ce(1),
                      e(s) == (e(r) + ce(1)) * (e(r) + ce(1)),
                      cfa.le(e(r) * e(r), e(n)))
        V, F = BoolVal(True), BoolVal(False)
        if orient == "pre":
            return {"system": V, "do": base,
                    "body": And(base, cfa.le(s, n), Not(cfa.overflow(S))),
                    "stop": And(base, cfa.gt(s, n)), "error": F}
        return {"system": V, "do": base, "body": base,
                "stop": And(base, cfa.gt(s, n)), "error": F}

    def testa(w, B, kind, timeout=5000):
        cfa = CFA(w, B, kind)
        for orient, gera in (("pre", chcs_pre), ("pos", chcs_pos)):
            H = gera(cfa)
            r = resolve(H, timeout=timeout)
            print(f"{kind} w={w} B={B} {orient}: Spacer {r['res']} ({r['tempo']:.1f}s)")
            if r["res"] == "sat":
                print("   modelo do Spacer válido:",
                      all(l["válida"] for l in verifica(H, r["asserc"])))
            elif r["res"] == "unsat":
                tr = r["traço"]
                print("   traço:", " → ".join(e["local"] for e in tr) if tr else None)
            lin = verifica(H, modelo_candidato(cfa, orient))
            print("   modelo candidato válido:", all(l["válida"] for l in lin))

    testa(4, 9, "bv")      # esperado: seguro
    testa(4, 10, "bv")     # esperado: inseguro
    return contraexemplo, modelo_candidato, resolve


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 6. R3 — O maior $B$ seguro

    ### 6.1 `B_max(w)` e dedução

    $$B_{max}(w) = \left(2^{w/2} - 1\right)^2$$

    Seja $k = 2^{w/2}$, logo $k^2 = 2^w$. No início de uma iteração, $s = (r+1)^2$ e $t = 2r+1$. A iteração entra em `body` se $s \le n$ e, depois dela, $s' = (r+2)^2$. Há *overflow* sse $s' > M = k^2-1$, isto é, $(r+2)^2 \ge k^2$, isto é, $r + 2 \ge k$.

    - A primeira iteração com *overflow* tem $r = k-2$, e só é executada se $s = (k-1)^2 \le n$.
    - Logo existe *overflow* sse $n \ge (k-1)^2$.
    - O menor $n$ com *overflow* é $(k-1)^2$, e **todo** $n < (k-1)^2$ é seguro.
    - Portanto o maior $B$ com `error` inacessível é $B_{max} = (k-1)^2$, e com $B_{max}+1$ o $n = B_{max}$ chega a `error`.

    Exemplos: $w = 2 \to 1$; $4 \to 9$; $6 \to 49$; $8 \to 225$.

    ### 6.2 Validação por execução

    Para $w = 2, 4, \dots, 12$ o notebook faz `assert menor_overflow(w) == B_max(w)`. Passa em todos. A tabela da secção 1 mostra o mesmo até $w=14$.

    ### 6.3 `valida_traco(cfa, tr)`

    Verifica que um traço é um traço **do CFA**:

    1. começa em `system` e acaba em `error`;
    2. cada par consecutivo `(l, l')` é um ramo do CFA;
    3. cada passo satisfaz $\mathsf{T}_l(\mathsf{X},\mathsf{X}') \wedge \mathsf{sw}_{l,l'}(\mathsf{X}')$, avaliado com os valores concretos do traço (substituição + `simplify` + `is_true`).

    ### 6.4 `prova_B(w, kind)`

    Para $B_{max}(w)$ ("seguro") e $B_{max}(w)+1$ ("inseguro"), nos dois sistemas (`pre` e `pos`):

    - **Seguro.** `prova = "modelo do Spacer"` se o Spacer devolveu `sat` e todas as CHCs do modelo são válidas. Caso contrário, `"modelo candidato"` se o modelo candidato tem todas as CHCs válidas. Senão `"FALHOU"`.
    - **Inseguro.** Obtém um traço (de `resolve`, se o Spacer deu `unsat`; senão diretamente de `contraexemplo`) e valida-o com `valida_traco`. `prova = "unsat + traço"` se o Spacer também deu `unsat`, `"traço"` se só há traço. A coluna `n do traço` mostra o `n` escolhido no `havoc`.

    > **Porque o traço chega como prova de "não há modelo".** Um traço concreto de `system` até `error` que respeita $\mathsf{T}$ e $\mathsf{sw}$ obriga qualquer interpretação que satisfaça as CHCs de transição a ter $P_{error}$ (ou $Q_{error}$) verdadeiro naquele estado. Isso contradiz `error→⊥`, logo o sistema é `unsat`. Por isso `"traço"` sozinho é uma prova válida de insegurança, mesmo quando o Spacer dá `unknown`.

    Uma asserção no notebook exige que nenhuma linha tenha `prova == "FALHOU"`.

    ### 6.5 Resultados (`resultados_B`)

    *Valores observados numa execução com `TIMEOUT_MS = 30000`; a tabela `resultados_B` do notebook mostra a execução corrente e pode diferir nos tempos e em `unknown` contra `sat`/`unsat`. O que não muda é a coluna `prova`: nunca `FALHOU`.*

    | $w$ | Tipo | $B_{max}$ — seguro | $B_{max}+1$ — inseguro |
    |---|---|---|---|
    | 2 | `bv` / `int` | `sat` (modelo do Spacer), `pre` e `pos` | `unsat` + traço (n=1) |
    | 4 | `bv` / `int` | `sat` (modelo do Spacer), ≤ 0.3 s | `unsat` + traço (n=9) |
    | 6 | `bv` | `unknown` → **modelo candidato** | `unsat` (9.4 s) + traço (n=49) |
    | 6 | `int` | `pre`: `unknown` → candidato; `pos`: `sat` (1.2 s) | `unsat` + traço (n=49) |
    | 8 | `bv` | `unknown` → **modelo candidato** | `unknown` → **só traço** (n=225) |
    | 8 | `int` | `unknown` → **modelo candidato** | `pre`: só traço; `pos`: `unsat` (13.4 s) + traço |

    Em todos os casos os traços são válidos no CFA e o `n` do traço é exatamente $B_{max}$.
    """)
    return


@app.cell
def _(
    CFA,
    NAMES,
    chcs_pos,
    chcs_pre,
    contraexemplo,
    menor_overflow,
    modelo_candidato,
    resolve,
    verifica,
):
    def B_max(w):
        """Maior B seguro: (2^(w/2) - 1)^2, para w par."""
        return (2**(w // 2) - 1) ** 2

    # validação obrigatória: o menor n com overflow é exatamente B_max(w)
    for _w in range(2, 13, 2):
        assert menor_overflow(_w) == B_max(_w), _w
    print("menor n com overflow == B_max(w) para w = 2..12")

    def valida_traco(cfa, tr):

        if tr is None or tr[0]["local"] != "system" or tr[-1]["local"] != "error":
            return False

        for a, b in zip(tr, tr[1:]):
            l, l2 = a["local"], b["local"]
            if (l, l2) not in cfa.sw:
                return False
            sub = ([(cfa.X[v], cfa.c(a[v])) for v in NAMES]
                   + [(cfa.X_[v], cfa.c(b[v])) for v in NAMES])
            cond = And(cfa.T[l](cfa.X, cfa.X_), cfa.sw[(l, l2)](cfa.X_))
            if not is_true(simplify(substitute(cond, *sub))):
                return False
        return True

    def prova_B(w, kind, timeout=5000):
   
        linhas = []
        for B, esperado in ((B_max(w), "seguro"), (B_max(w) + 1, "inseguro")):
            cfa = CFA(w, B, kind)
            for orient, gera in (("pre", chcs_pre), ("pos", chcs_pos)):
                H = gera(cfa)
                r = resolve(H, timeout=timeout)
                lin = {"w": w, "tipo": kind, "B": B, "esperado": esperado,
                       "sistema": orient, "spacer": r["res"],
                       "tempo spacer (s)": round(r["tempo"], 1)}
                if esperado == "seguro":
                    ok_sp = r["res"] == "sat" and all(x["válida"] for x in verifica(H, r["asserc"]))
                    ok_cand = all(x["válida"] for x in verifica(H, modelo_candidato(cfa, orient)))
                    lin["prova"] = ("modelo do Spacer" if ok_sp
                                    else "modelo candidato" if ok_cand else "FALHOU")
                else:
                    tr = r.get("traço") or contraexemplo(cfa)   # unknown: só o traço
                    lin["traço válido"] = valida_traco(cfa, tr)
                    lin["n do traço"] = tr[1]["n"] if tr else None   # n escolhido no havoc
                    lin["prova"] = ("unsat + traço" if r["res"] == "unsat" and lin["traço válido"]
                                    else "traço" if lin["traço válido"] else "FALHOU")
                linhas.append(lin)
        return linhas

    # traço exemplo (w = 4, B = 10), impresso e validado
    _cfa = CFA(4, B_max(4) + 1, "int")
    _tr = contraexemplo(_cfa)
    for _e in _tr:
        print(_e)
    print("traço válido no CFA:", valida_traco(_cfa, _tr))
    return B_max, prova_B


@app.cell
def _(TIMEOUT_MS, VALORES_W, prova_B):
    resultados_B = [l for _w in VALORES_W for _k in ("bv", "int")
                    for l in prova_B(_w, _k, timeout=TIMEOUT_MS)]
    assert all(l["prova"] != "FALHOU" for l in resultados_B)
    mo.ui.table(resultados_B, selection=None)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 7. R4 — Terminação

    ### 7.1 Função de *ranking*

    $$\rho(\mathsf{X}) = n - s$$

    calculada em **inteiros matemáticos** (`BV2Int` em `bv`), para o $\rho$ não dar a volta.

    ### 7.2 Condições provadas (`termina(cfa, inv)`)

    `inv` é o invariante de `do` do sistema `pre`, para $B = B_{max}(w)$. Provam-se (cada uma por `unsat` da negação):

    1. **Limitação:** $\mathit{inv} \wedge s \le n \;\to\; \rho(\mathsf{X}) \ge 0$.
    2. **Decréscimo:** $\mathit{inv} \wedge \mathsf{sw}_{do,body}(\mathsf{X}) \wedge \mathsf{T}_{body}(\mathsf{X},\mathsf{X}') \;\to\; \rho(\mathsf{X}') < \rho(\mathsf{X})$.

    **Porque se verifica o decréscimo:** $\rho(\mathsf{X}') = n - s - t - 2 < n - s$ porque $t + 2 > 0$. Em `int` a positividade de $t$ vem do invariante ($t = 2r+1$, $r \ge 0$). O ramo `do → body` já inclui `¬overflow`, logo em `bv` não há volta.

    **Porque isto garante terminação.** Cada vez que o ciclo é percorrido a partir de `do` com guarda verdadeira, $\rho \ge 0$ e $\rho$ decresce estritamente. Uma sequência estritamente decrescente de naturais é finita, logo o ciclo é percorrido um número finito de vezes. Depois, o único ramo possível é `do → stop` ou `do → error`, ambos terminais. Note-se que $\rho(\mathsf{X}')$ pode ser negativo: é o caso em que $s' > n$ e o ciclo sai, o que não afeta o argumento.

    ### 7.3 Origem do invariante (`invariante_do`)

    Para cada $w$ e `kind`, tenta-se o Spacer (`pre`, 2 s). O invariante do Spacer só é usado se:

    1. o modelo devolvido satisfaz todas as CHCs (`verifica`); e
    2. com ele, as duas condições do ranking se verificam.

    Caso contrário usa-se o do modelo candidato (secção 5.7), cujas CHCs são verificadas (`assert`). Em qualquer caso, `inv` é um modelo comprovado do sistema `pre`, ou seja, sobre-aproxima os estados acessíveis de `do`. A coluna `invariante` da tabela indica qual foi usado e **pode mudar** entre execuções (variabilidade do Spacer), sem afetar a validade da prova. Em todos os casos `rho >= 0` e `rho desce` são verdadeiras (asserção no notebook).

    > **Nota.** A condição 1 só precisa da guarda, não do invariante. A condição 2 precisa de $t + 2 > 0$, que um invariante do Spacer mais fraco pode não implicar: foi o que se observou numa execução com $w=4$, `int`, e é por isso que se testa a condição 2 antes de aceitar o invariante do Spacer.

    ---
    """)
    return


@app.cell
def _(B_max, CFA, VALORES_W, chcs_pre, modelo_candidato, spacer, verifica):
    def rho(cfa, S):
        if cfa.kind == "int":
            return S["n"] - S["s"]
        return BV2Int(S["n"]) - BV2Int(S["s"])

    def termina(cfa, inv):

        S, S_ = cfa.X, cfa.X_
        c1 = Implies(And(inv, cfa.le(S["s"], S["n"])), rho(cfa, S) >= 0)
        c2 = Implies(And(inv, cfa.sw[("do", "body")](S), cfa.T["body"](S, S_)),
                        rho(cfa, S_) < rho(cfa, S))
        res = {}
        for nome, c in (("rho >= 0", c1), ("rho desce", c2)):
            sol = Solver()
            sol.add(Not(c))
            res[nome] = sol.check() == unsat
        return res

    def invariante_do(cfa, timeout=2000):
        """Invariante de `do` (sistema pre). Usa o do Spacer só se for um modelo verificado
        das CHCs e bastar para o ranking; senão usa o modelo candidato (também verificado)."""
        H = chcs_pre(cfa)
        r = spacer(H, timeout=timeout)
        if r["res"] == "sat" and all(x["válida"] for x in verifica(H, r["asserc"])):
            if all(termina(cfa, r["asserc"]["do"]).values()):
                return r["asserc"]["do"], "Spacer"
        cand = modelo_candidato(cfa, "pre")
        assert all(x["válida"] for x in verifica(H, cand))
        return cand["do"], "candidato"

    _linhas = []
    for _w in VALORES_W:
        for _k in ("bv", "int"):
            _cfa = CFA(_w, B_max(_w), _k)
            _inv, _origem = invariante_do(_cfa)
            _linhas.append({"w": _w, "tipo": _k, "invariante": _origem, **termina(_cfa, _inv)})
    assert all(l["rho >= 0"] and l["rho desce"] for l in _linhas)
    mo.ui.table(_linhas, selection=None)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 8. Declaração de uso de LLM

    O código assinala com `# LLM IN … # LLM out` os blocos gerados com apoio de um LLM: `mostra` e `mermaid_cfa` (secção 3).

    Além disso, o Claude foi utilizado para gerar toda a documentação em Markdown deste trabalho, bem como para explicar a matéria e aconselhar sobre as estratégias adotadas.

    Claude 1: https://claude.ai/share/e4378d80-5bdf-4bbc-9613-122fb6a41c2d

    Claude 2: https://claude.ai/share/a3c32348-4521-4492-a887-6dc3855d34ff

    Claude 3: https://claude.ai/share/26c21c74-919f-4124-8af3-a8eb22319628
    """)
    return


if __name__ == "__main__":
    app.run()
