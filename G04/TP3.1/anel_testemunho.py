# /// script
# dependencies = [
#     "marimo",
#     "pysmt==0.10.0",
#     "z3-solver",
# ]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.1"
app = marimo.App(width="full")

with app.setup:
    import marimo as mo
    import z3
    from z3 import Bool, And, Not, Solver, Or, sat, Int, is_true, Sum, If, Implies, substitute, unsat, Tactic
    from pdr_lia import app as pdr_app


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 1
    """)
    return


@app.function
# ==================== funções auxiliares da função transição ====================

def inativo(state, i):
    return And(Not(state[f'w{i}']), Not(state[f'c{i}']))


@app.class_definition
class Anel:
    def __init__(self, N=3, regenera=False):
        self.N = N
        self.vars = [f'{v}{i}' for v in 'wct' for i in range(N)]
        self.regenera = regenera

# ==================== declare ====================
    def declare(self, i):
        return {v : Bool(f'{v}_{i}') for v in self.vars}

# ==================== init ====================
    def init(self, state):
        constraints = []

        for i in range(self.N):
            constraints.append(And(Not(state[f'w{i}']), Not(state[f'c{i}'])))
            if(i != 0):
                constraints.append(Not(state[f't{i}']))
        constraints.append(state['t0'])

        return And(constraints)

# ==================== transições ====================
    def igual(self, curr, prox, *ignorar):
        return And([prox[v] == curr[v] for v in self.vars if v not in ignorar])

    def trans(self, curr, prox):
        mov = []
        for i in range(self.N):
            next = (i+1) % self.N

            # pedir-
            mov.append(
                And(inativo(curr,i),
                    prox[f'w{i}'],
                    self.igual(curr, prox, f'w{i}')))

            # entrar
            mov.append(
                And(curr[f'w{i}'],
                    curr[f't{i}'],
                    Not(prox[f'w{i}']),
                    prox[f'c{i}'],
                    self.igual(curr, prox, f'w{i}', f'c{i}')))

            # sair
            mov.append(
                And(curr[f'c{i}'],
                    Not(prox[f'c{i}']),
                    Not(prox[f't{i}']),
                    prox[f't{next}'],
                    self.igual(curr, prox, f'c{i}', f't{i}', f't{next}')))

            # passar
            mov.append(
                And(inativo(curr,i),
                    curr[f't{i}'],
                    Not(prox[f't{i}']),
                    prox[f't{next}'],
                    self.igual(curr, prox, f't{i}', f't{next}')))

            # regenera
            if self.regenera:
                mov.append(
                    And(And(curr[f'w{i}'], Not(curr[f't{i}'])),
                        prox[f't{i}'],
                        self.igual(curr, prox, f't{i}')))

        return(Or(mov))

    def erro(self, state):
        mov = []
        for i in range(self.N - 1):
            for j in range(i + 1, self.N):
                mov.append(
                    And(
                        state[f'c{i}'],
                        state[f'c{j}']
                    )
                )
        return Or(mov)

    def anel(self):
        return (self.declare, self.init, self.trans, self.erro)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 2
    """)
    return


@app.function
def k_inducao(declare,init,trans,inv,K):
    solver = Solver()
    for k in range(1, K):
        states = [declare(i) for i in range(k)]
        base = [init(states[0])]
        for i in range(k-1):
            base.append(trans(states[i], states[i+1]))

        caso_base = And(And(base), Or([Not(inv(s)) for s in states]))
        solver.add(caso_base)

        if solver.check() == sat:
            print(f"Falha caso base com k = {k}")
            model = solver.model()
            print(model)
            return False
        solver.reset()
        states = [declare(i) for i in range(k+1)]
        inductive = []
        for i in range(k):
            inductive.append(inv(states[i]))
            inductive.append(trans(states[i], states[i+1]))

        inductive.append(Not(inv(states[k])))
        step_case = And(inductive)

        solver.add(step_case)

        if solver.check() == sat:
            print(f"Falha caso indutivo k = {k}")
            model = solver.model()
            for i, s in enumerate(states):
                ativos = [v for v, x in s.items() if is_true(model.eval(x, model_completion=True))]
                print(f"  estado {i}: {ativos}")

        else:
            print(f"Invariante válido para k = {k}")
            return True
        solver.reset()

    return False


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### teste
    """)
    return


@app.cell
def _():
    def _():
        a = Anel(2, regenera=False)

        k_inducao(a.declare,a.init,a.trans,lambda s: Not(a.erro(s)), 10)
        return 
    _()
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 3
    ### Extrair os dados do pdr_lia.py
    """)
    return


@app.cell
async def _():
    _r = await pdr_app.embed()
    CFA = _r.defs["CFA"]
    PDR = _r.defs["PDR"]
    spacer = _r.defs["spacer"]
    return CFA, PDR, spacer


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Converter o anel para CFA
    """)
    return


@app.function
def anel_para_cfa(S, CFA):
    X  = {v: Int(v) for v in S.vars}
    Xp = {v: Int(v + "'") for v in S.vars}
    cur = {v: X[v] == 1 for v in S.vars}
    nxt = {v: Xp[v] == 1 for v in S.vars}
    dom   = And([Or(Xp[v] == 0, Xp[v] == 1) for v in S.vars])   # X' ∈ {0,1}
    mesmo = And([Xp[v] == X[v] for v in S.vars])
    ramos = {
        ("system", "do"): And(S.init(nxt), dom),
        ("do", "do"):     And(S.trans(cur, nxt), dom),
        ("do", "error"):  And(S.erro(cur), mesmo, dom),
    }
    return CFA(S.vars, ramos, f"anel N={S.N} regenera={S.regenera}")


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### PDR
    """)
    return


@app.cell
def _(CFA, PDR):
    def _():
        import time
        for reg in (False, True):
            S = Anel(2, regenera=reg)
            res, inv = PDR(anel_para_cfa(S, CFA), max_N=15, max_passos=2000).resolve()
            if res == "sat":                      # seguro: inv é um dicionário de invariantes
                X = {v: Int(v) for v in S.vars}
                f = lambda s: substitute(inv["do"], *[(X[v], If(s[v], 1, 0)) for v in S.vars])
                print(reg, res, e_invariante(S, f))
            else:                                 # unsat: inseguro, inv é o caminho até ao erro
                print(reg, res, inv)
        return 


    _()
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Verificação independente
    """)
    return


@app.function
def e_invariante(S, inv):
    curr, next = S.declare(0), S.declare(1)
    solver = Solver()    
    
    solver.add(And(S.init(curr), Not(inv(curr))))
    if solver.check() == sat:
        print("Não é invariante.\nFalha no teste 1.")
        return False 
        
    solver.reset()
    solver.add(And(inv(curr), S.trans(curr, next), Not(inv(next))))
    if solver.check() == sat:
        print("Não é invariante.\nFalha no teste 2.")
        return False 

    solver.reset()
    solver.add(And(inv(curr), S.erro(curr)))
    if solver.check() == sat:
        print("Não é invariante.\nFalha no teste 3.")
        return False 

    print("É invariante.")
    return True


@app.cell
def _():
    anel = Anel(3, regenera=False)
    e_invariante(anel, lambda s: Not(anel.erro(s)))

    mao = lambda s: And(Sum([If(s[f't{i}'], 1, 0) for i in range(anel.N)]) == 1,
                        *[Implies(s[f'c{i}'], s[f't{i}']) for i in range(anel.N)],
                        Not(anel.erro(s)))

    e_invariante(anel, mao)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Interpolantes e invariantes

    Usamos o código do professor (`cap4_1_interpolantes_invariantes.py`): o interpolante é calculado com
    `itp_spacer`, que reduz o problema a CHCs e chama o Spacer, e já elimina os quantificadores do resultado
    (táticas `qe2`/`qe`). Usamos também o `unsat` desse notebook, que levanta erro se o solver responder `unknown`.
    """)
    return


@app.cell
def _():
    from cap4_1_interpolantes_invariantes import app as itp_app

    return (itp_app,)


@app.cell
async def _(itp_app):

    _r = await itp_app.embed()
    itp_spacer = _r.defs["INTERPOLANTES"]["Spacer (CHC)"]
    e_unsat = _r.defs["unsat"]
    return e_unsat, itp_spacer


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### itp_mc

    Implementação do algoritmo da 1ª parte do Capítulo 4:

    1. $R_0 = \mathsf{I}(X_0)$, $U_0 = \mathsf{E}(Y_0)$.
    2. Se $Q_{n,m} = R_n \land (X_n = Y_m) \land U_m$ é satisfazível, o sistema é **inseguro**.
    3. Senão calcula-se o interpolante $C$ de $(R_n \land X_n = Y_m,\; U_m)$; só depende de $Y_m$.
    4. Se $C \land \mathsf{T} \land \neg C'$ é unsat, $C$ é invariante e o sistema é **seguro**.
    5. Senão, rotina do majorante: $S \gets C$; enquanto $S(X_n)\land\mathsf{T}(X_n,Y_m)\land U_m$ for unsat,
       calcula-se o interpolante $C^\ast$; se $C^\ast \to S$, $S$ é invariante; senão $S \gets S \lor C^\ast$.
    6. Senão incrementa-se $n$ ou $m$, alternadamente.

    **Escolha nossa: $R_n$ e $U_m$ com a transição reflexiva** $\mathsf{T} \lor (X = X')$. Assim $R_n$ descreve os estados
    alcançáveis em **até** $n$ passos (não exatamente $n$) e $U_m$ os que chegam ao erro em até $m$ passos. Isto não muda o
    conjunto de estados alcançáveis, mas garante $\mathsf{I} \to C$ (porque $\mathsf{I} \subseteq R_n$) e
    $C \land \mathsf{E}$ unsat (porque $\mathsf{E} \subseteq U_m$). Sem isto, o interpolante só contém os estados a
    exatamente $n$ passos e podia falhar o primeiro teste de `e_invariante`. Os testes de invariância (passos 4 e 5) usam a
    transição $\mathsf{T}$ original.

    Os limites são `max_iter` pares $(n,m)$ e `max_maj` iterações do majorante.
    """)
    return


@app.cell
def _(e_unsat, itp_spacer):
    def itp_mc(S, max_iter=20, max_maj=10):
        X = lambda i: S.declare(f"x{i}")
        Y = lambda j: S.declare(f"y{j}")
        iguais = lambda a, b: And([a[v] == b[v] for v in S.vars])
        T_refl = lambda a, b: Or(S.trans(a, b), iguais(a, b))
        para = lambda f, de, em: substitute(f, *[(de[v], em[v]) for v in S.vars])

        def seguro(Inv, n, m, it):
            # devolve o invariante como função de um estado, tal como e_invariante espera
            return {"res": "safe", "n": n, "m": m, "iter": it,
                    "inv": lambda s, Inv=Inv, Xn=X(n): para(Inv, Xn, s), "formula": Inv}

        n = m = 0
        Rn, Um = S.init(X(0)), S.erro(Y(0))
        for it in range(1, max_iter + 1):
            A = And(Rn, iguais(X(n), Y(m)))
            if not e_unsat(A, Um):                                   # passo 2
                return {"res": "unsafe", "n": n, "m": m, "iter": it, "inv": None}
            C = para(itp_spacer(A, Um), Y(m), X(n))                  # passo 3: C(X_n)
            if e_unsat(C, S.trans(X(n), X(n + 1)), Not(para(C, X(n), X(n + 1)))):
                return seguro(C, n, m, it)                           # passo 4
            Sup = C                                                  # passo 5: majorante
            for _ in range(max_maj):
                A5 = And(Sup, S.trans(X(n), Y(m)))
                if not e_unsat(A5, Um):
                    break
                try:
                    Cs = para(itp_spacer(A5, Um), Y(m), X(n))
                except (RuntimeError, z3.Z3Exception):          # Spacer/qe sem resposta: o majorante falha
                    break
                if e_unsat(Cs, Not(Sup)):
                    return seguro(Sup, n, m, it)
                Sup = z3.simplify(Or(Sup, Cs))
            if it % 2:                                               # passo 6: alterna n e m
                Rn = And(Rn, T_refl(X(n), X(n + 1)))
                n += 1
            else:
                Um = And(Um, T_refl(Y(m + 1), Y(m)))
                m += 1
        return {"res": "unknown", "n": n, "m": m, "iter": max_iter, "inv": None}

    return (itp_mc,)


@app.cell
def _(itp_mc):
    def _():
        for reg in (False, True):
            S = Anel(2, regenera=reg)
            r = itp_mc(S)
            print(f"regenera={reg}: {r['res']} em (n,m) = ({r['n']},{r['m']}), {r['iter']} iterações")
            if r["res"] == "safe":
                print(f"  invariante com {n_clausulas(r['formula'])} cláusulas em CNF")
                e_invariante(S, r["inv"])
    _()
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 4

    Com a regra **regenerar**, um processo à espera e sem testemunho cria um testemunho novo. Passam a poder existir dois
    testemunhos e, portanto, dois processos na secção crítica.

    `bmc(S, K)` testa $k = 0, 1, \dots, K$ por ordem crescente; o primeiro $k$ satisfazível dá o traço mais curto.
    Para saber que regra e que processo se moveram em cada passo, `regra` compara dois estados consecutivos.
    `valida_traco` confirma, sem usar o solver, que o traço começa em $\mathsf{I}$, que cada passo satisfaz
    $\mathsf{T}$ e que acaba em $\mathsf{E}$: substitui as variáveis pelos valores concretos e simplifica.
    """)
    return


@app.function
def bmc(S, K):
    for k in range(K + 1):
        X = [S.declare(f"b{i}") for i in range(k + 1)]
        s = Solver()
        s.add(S.init(X[0]), S.erro(X[k]), *[S.trans(X[i], X[i + 1]) for i in range(k)])
        if s.check() == sat:
            m = s.model()
            return [{v: is_true(m.eval(st[v], model_completion=True)) for v in S.vars} for st in X]
    return None


@app.function
def regra(a, b, N):
    """Que regra e que processo levam do estado a ao estado b."""
    for i in range(N):
        w, c, t = f"w{i}", f"c{i}", f"t{i}"
        if not a[w] and b[w]:
            return "pedir", i
        if a[w] and not b[w] and b[c]:
            return "entrar", i
        if a[c] and not b[c]:
            return "sair", i
        if a[t] and not b[t]:
            return "passar", i
    for i in range(N):
        if not a[f"t{i}"] and b[f"t{i}"]:
            return "regenerar", i
    return "?", None


@app.function
def valida_traco(S, tr):
    val = lambda st: {v: z3.BoolVal(x) for v, x in st.items()}
    ok = lambda f: is_true(z3.simplify(f))
    return (ok(S.init(val(tr[0])))
            and all(ok(S.trans(val(a), val(b))) for a, b in zip(tr, tr[1:]))
            and ok(S.erro(val(tr[-1]))))


@app.function
def mostra_traco(S, tr):
    linhas = ["| passo | regra | processo | variáveis verdadeiras |", "|---|---|---|---|"]
    linhas.append(f"| 0 | início | | {', '.join(v for v in S.vars if tr[0][v])} |")
    for k, (a, b) in enumerate(zip(tr, tr[1:]), 1):
        r, i = regra(a, b, S.N)
        linhas.append(f"| {k} | {r} | {i} | {', '.join(v for v in S.vars if b[v])} |")
    return "\n".join(linhas)


@app.cell
def _():
    S4 = Anel(2, regenera=True)
    traco = bmc(S4, 10)
    assert traco is not None and valida_traco(S4, traco)
    assert bmc(Anel(2, regenera=False), 10) is None
    mo.md(f"**Traço de erro mais curto (N = 2, com regeneração): {len(traco) - 1} passos.** "
          f"Validado: {valida_traco(S4, traco)}\n\n" + mostra_traco(S4, traco))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Os dois algoritmos da alínea 3 também detetam a insegurança: o PDR responde `unsat` (as CHCs não têm modelo, ou seja,
    `error` é alcançável) e o `itp_mc` responde `unsafe`. Isto é confirmado na tabela da alínea 5, para todos os $N$.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 5

    Para cada $N$ e cada variante corremos o PDR (`pdr_lia.py`), o `itp_mc` e o Spacer (a função `spacer` do
    `pdr_lia.py`, sobre o mesmo CFA). Registamos:

    - **resultado**: `safe` ou `unsafe` (no PDR e no Spacer, `sat` quer dizer seguro);
    - **tempo** em segundos;
    - **iterações**: frames do PDR, pares $(n,m)$ do `itp_mc`; o Spacer não as expõe;
    - **invariante**: número de lemas do PDR, número de cláusulas em CNF para o `itp_mc` e o Spacer.

    Como referência independente usamos uma **pesquisa em largura** em Python puro, sem Z3, sobre todos os estados
    alcançáveis. Os `assert` no fim confirmam que os três algoritmos concordam com a BFS e entre si, e que todos os
    invariantes passam em `e_invariante`.

    **Limite.** A tabela corre para $N = 2, 3$ (cerca de 30 s). Com $N = 4$ todos os algoritmos continuam a acertar e
    todos os invariantes passam em `e_invariante`, mas a execução demora cerca de 18 minutos:

    | N = 4 | PDR | itp_mc | Spacer |
    |---|---|---|---|
    | segura | 197 s, 8 frames, 486 lemas | 455 s, 12 pares (6,5) | 1,4 s |
    | regenera | 392 s | 12 s, (3,2) | 1,8 s |

    O Spacer escala muito melhor: é um PDR completo, com generalização por interpolação. O PDR didático só
    generaliza retirando literais, e o `itp_mc` paga a eliminação de quantificadores dos interpolantes, que crescem
    com $N$. Por isso paramos em $N = 3$; basta mudar `NS` para incluir 4.
    """)
    return


@app.function
def bfs_seguro(N, regenera=False):
    """Exploração exaustiva dos estados alcançáveis. Estado = (w, c, t), cada um um tuplo de N booleanos."""
    def muda(tup, **novos):
        l = list(tup)
        for i, x in novos.items():
            l[int(i)] = x
        return tuple(l)

    def sucessores(s):
        w, c, t = s
        for i in range(N):
            j = (i + 1) % N
            inativo = not w[i] and not c[i]
            if inativo:
                yield muda(w, **{str(i): True}), c, t                                  # pedir
            if w[i] and t[i]:
                yield muda(w, **{str(i): False}), muda(c, **{str(i): True}), t         # entrar
            if c[i]:
                yield w, muda(c, **{str(i): False}), muda(t, **{str(i): False, str(j): True})  # sair
            if inativo and t[i]:
                yield w, c, muda(t, **{str(i): False, str(j): True})                   # passar
            if regenera and w[i] and not t[i]:
                yield w, c, muda(t, **{str(i): True})                                  # regenerar

    ini = (tuple([False] * N), tuple([False] * N), tuple(i == 0 for i in range(N)))
    vistos, fila = {ini}, [ini]
    while fila:
        s = fila.pop()
        if sum(s[1]) >= 2:
            return False
        for p in sucessores(s):
            if p not in vistos:
                vistos.add(p)
                fila.append(p)
    return True


@app.function
def n_clausulas(f):
    return len(z3.Then("simplify", "tseitin-cnf")(f)[0])


@app.function
def int_para_bool(S, f):
    """Invariante do CFA (inteiros 0/1) -> invariante sobre um estado booleano."""
    X = {v: Int(v) for v in S.vars}
    return lambda s: substitute(f, *[(X[v], If(s[v], 1, 0)) for v in S.vars])


@app.cell
def _(CFA, PDR, itp_mc, spacer):
    import time, io, contextlib

    def verifica(S, inv):
        with contextlib.redirect_stdout(io.StringIO()):      # e_invariante imprime; aqui só queremos o valor
            return e_invariante(S, inv)

    def corre(N, reg):
        S, linhas = Anel(N, regenera=reg), []
        cfa = anel_para_cfa(S, CFA)

        t0 = time.perf_counter()
        pdr = PDR(cfa, max_N=20, max_passos=5000)
        res, w = pdr.resolve()
        t = time.perf_counter() - t0
        ok = verifica(S, int_para_bool(S, w["do"])) if res == "sat" else None
        linhas.append(("PDR", {"sat": "safe", "unsat": "unsafe"}.get(res, res), t, pdr.N,
                       len(pdr.lemas["do"]) if res == "sat" else "", ok))

        t0 = time.perf_counter()
        r = itp_mc(S)
        t = time.perf_counter() - t0
        ok = verifica(S, r["inv"]) if r["res"] == "safe" else None
        linhas.append(("itp_mc", r["res"], t, f"{r['iter']} ({r['n']},{r['m']})",
                       n_clausulas(r["formula"]) if r["res"] == "safe" else "", ok))

        t0 = time.perf_counter()
        res, w = spacer(cfa, timeout_ms=60_000)
        t = time.perf_counter() - t0
        ok = verifica(S, int_para_bool(S, w["do"])) if res == "sat" else None
        linhas.append(("Spacer", {"sat": "safe", "unsat": "unsafe"}.get(res, res), t, "",
                       n_clausulas(w["do"]) if res == "sat" else "", ok))
        return linhas

    # N = 4 também funciona, mas demora cerca de 18 minutos (ver o texto acima); por isso paramos em N = 3
    NS = (2, 3)
    resultados = []
    for _N in NS:
        for _reg in (False, True):
            _ref = "safe" if bfs_seguro(_N, _reg) else "unsafe"
            for _alg, _res, _t, _it, _dim, _ok in corre(_N, _reg):
                resultados.append(dict(N=_N, variante="regenera" if _reg else "segura", algoritmo=_alg,
                                       resultado=_res, bfs=_ref, tempo=_t, iteracoes=_it, invariante=_dim,
                                       e_invariante=_ok))
    return NS, resultados


@app.cell
def _(resultados):
    _l = ["| N | variante | algoritmo | resultado | BFS | tempo (s) | iterações | invariante | e_invariante |",
          "|---|---|---|---|---|---|---|---|---|"]
    for _r in resultados:
        _l.append(f"| {_r['N']} | {_r['variante']} | {_r['algoritmo']} | {_r['resultado']} | {_r['bfs']} | "
                  f"{_r['tempo']:.2f} | {_r['iteracoes']} | {_r['invariante']} | {'—' if _r['e_invariante'] is None else _r['e_invariante']} |")
    tabela = "\n".join(_l)
    print(tabela)
    mo.md(tabela)
    return


@app.cell
def _(NS, resultados):
    # testes automáticos pedidos no enunciado
    for _r in resultados:
        assert _r["resultado"] == _r["bfs"], f"{_r['algoritmo']} discorda da BFS: {_r}"
        assert _r["e_invariante"] is not False, f"invariante inválido: {_r}"
    for _N in NS:
        for _v in ("segura", "regenera"):
            assert len({_r["resultado"] for _r in resultados if _r["N"] == _N and _r["variante"] == _v}) == 1
    mo.md("**Todos os testes passaram**: os três algoritmos concordam com a BFS e entre si, "
          "e todos os invariantes passam em `e_invariante`.")
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Uso de LLM
    Neste trabalho, foi usado o Claude:
    * Para debugging de código nas transições
    * Resolução da função itp_mc an alínea 3, alínea 4 e alínea 5

    [Chat 1](https://claude.ai/share/34fac3ec-544f-43c9-9944-e5485d9966e0)

    [Chat 2](https://claude.ai/code/project/thread/cshk_01APysogP9wAa1GeYdTgC5PA2cSz9M3Yht8p9EC86fFP6D)
    """)
    return


if __name__ == "__main__":
    app.run()
