import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo
    import z3

    return mo, z3


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Capítulo 4 (1ª parte) — Interpolantes e invariantes

    Este notebook acompanha a secção *"Interpolantes e Invariantes"*.

    Sejam $A(x,w)$ e $B(w,y)$ fórmulas em que $x$ só ocorre em $A$, $y$ só ocorre em $B$ e $w$ são as variáveis
    comuns. Se $A\land B$ é insatisfazível, um **interpolante** de $(A,B)$ é uma fórmula $C$ tal que

    * $C$ só contém as variáveis comuns $w$;
    * $(A,\neg C)$ e $(C,B)$ são ambos mutuamente inconsistentes, isto é, $A\to C$ e $C\land B\to\bot$.

    O **teorema de Craig** garante a existência; $C$ é interpolante de $(A,B)$ sse $\neg C$ é interpolante de $(B,A)$.
    """)
    return


@app.cell
def _(z3):
    def free_vars(fml):
        """Conjunto das constantes não interpretadas (variáveis livres) de uma fórmula Z3."""
        seen, vs = set(), set()

        def fv(f):
            if f in seen:
                return
            seen.add(f)
            if z3.is_app(f):
                if f.num_args() == 0 and f.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    vs.add(f)
                for ch in f.children():
                    fv(ch)
            elif z3.is_quantifier(f):
                fv(f.body())

        fv(fml)
        return vs

    def tem_quantificadores(f):
        if z3.is_quantifier(f):
            return True
        return z3.is_app(f) and any(tem_quantificadores(ch) for ch in f.children())

    def sem_quantificadores(f, timeout=10_000):
        """Elimina os quantificadores de f (táticas qe2/qe), simplificando o resultado."""
        if not tem_quantificadores(f):
            return z3.simplify(f)       # atenção: a tática qe2 devolve [] (True!) para fórmulas sem quantificadores
        g = z3.Goal()
        g.add(f)
        t = z3.TryFor(z3.OrElse(z3.Then("qe2", "ctx-solver-simplify"),
                                z3.Then("qe", "ctx-solver-simplify")), timeout)
        return z3.simplify(z3.Or([z3.And(*sg) for sg in t(g)]))

    def existe(vs, f):
        """∃ vs · f, já sem quantificadores."""
        return sem_quantificadores(z3.Exists(list(vs), f)) if vs else z3.simplify(f)

    def unsat(*fs, timeout=10_000):
        s = z3.Solver()
        s.set("timeout", timeout)
        s.add(*fs)
        r = s.check()
        if r == z3.unknown:
            raise RuntimeError("o solver respondeu 'unknown'")
        return r == z3.unsat

    return existe, free_vars, sem_quantificadores, unsat


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Três formas de calcular um interpolante

    O texto refere que os *solvers* calculam interpolantes a partir de provas por refutação (MathSAT) ou, no
    Z3, através de CHCs (ver o *Exemplo C* da 3ª parte). Para fórmulas de aritmética linear há ainda duas
    escolhas canónicas, calculáveis por eliminação de quantificadores:

    | método | definição | propriedade |
    |---|---|---|
    | **mais forte** | $C_\bot\equiv\exists x\cdot A(x,w)$ | todo o interpolante $C$ verifica $C_\bot\to C$ |
    | **mais fraco** | $C_\top\equiv\neg\exists y\cdot B(w,y)$ | todo o interpolante $C$ verifica $C\to C_\top$ |
    | **Spacer (CHC)** | um modelo de $A\to\mathit{Itp}(w)$, $\;\mathit{Itp}(w)\land B\to\bot$ | qualquer um entre os dois |
    """)
    return


@app.cell
def _(existe, free_vars, sem_quantificadores, z3):
    def itp_forte(A, B):
        comuns = free_vars(A) & free_vars(B)
        return existe(free_vars(A) - comuns, A)

    def itp_fraco(A, B):
        comuns = free_vars(A) & free_vars(B)
        return z3.simplify(z3.Not(existe(free_vars(B) - comuns, B)))

    def itp_spacer(A, B, timeout=10_000):
        """Interpolação binária por redução a CHC (Exemplo C da 3ª parte)."""
        As, Bs = free_vars(A), free_vars(B)
        comuns = sorted(As & Bs, key=str)
        Itp = z3.Function("Itp", *([v.sort() for v in comuns] + [z3.BoolSort()]))
        C = Itp(*comuns)
        s = z3.SolverFor("HORN")
        s.set("timeout", timeout)
        s.add(z3.ForAll(list(As), z3.Implies(A, C)),
              z3.ForAll(list(Bs), z3.Implies(z3.And(C, B), z3.BoolVal(False))))
        r = s.check()
        if r != z3.sat:
            raise RuntimeError(f"o Spacer respondeu {r}")
        C = s.model().eval(C)
        # o modelo pode trazer quantificadores (∃k · …); elimina-se para simplificar os testes seguintes
        return sem_quantificadores(C) if "Exists" in str(C) or "ForAll" in str(C) else C

    INTERPOLANTES = {"mais forte (∃ de A)": itp_forte, "mais fraco (¬∃ de B)": itp_fraco, "Spacer (CHC)": itp_spacer}
    return (INTERPOLANTES,)


@app.cell
def _(free_vars, unsat, z3):
    def verifica_itp(A, B, C):
        """Verifica as três condições definidoras de interpolante."""
        return {
            "só variáveis comuns": free_vars(C) <= (free_vars(A) & free_vars(B)),
            "A → C": unsat(A, z3.Not(C)),
            "C ∧ B unsat": unsat(C, B),
        }

    return (verifica_itp,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Experimentar

    Variáveis inteiras disponíveis: `a b c k w x y z`. O exemplo inicial é o do texto (3ª parte, *Exemplo C*):
    $A\equiv x<a<y$ e $B\equiv y<b<x$; as variáveis comuns são $x,y$.
    """)
    return


@app.cell
def _(mo):
    A_ui = mo.ui.text(value="And(x < a, a < y)", label="A", full_width=True)
    B_ui = mo.ui.text(value="And(y < b, b < x)", label="B", full_width=True)
    mo.vstack([A_ui, B_ui])
    return A_ui, B_ui


@app.cell
def _(A_ui, B_ui, INTERPOLANTES, mo, unsat, verifica_itp, z3):
    _amb = {n: getattr(z3, n) for n in ("And", "Or", "Not", "Implies", "If")}
    _amb.update({v: z3.Int(v) for v in "a b c k w x y z".split()})
    try:
        _A, _B = eval(A_ui.value, _amb), eval(B_ui.value, _amb)
        if not unsat(_A, _B):
            _out = mo.md("$A\\land B$ é **satisfazível**: não existe interpolante.")
        else:
            _lin = []
            for _nome, _f in INTERPOLANTES.items():
                try:
                    _C = _f(_A, _B)
                    _v = verifica_itp(_A, _B, _C)
                    _d = verifica_itp(_B, _A, z3.Not(_C))
                    _lin.append(f"| {_nome} | `{_C}` | " + " ".join("✅" if x else "❌" for x in _v.values())
                                + f" | {'✅' if all(_d.values()) else '❌'} |")
                except Exception as _e:
                    _lin.append(f"| {_nome} | erro: `{_e}` | | |")
            _out = mo.md("| método | $C$ | comuns · $A\\to C$ · $C\\land B$ unsat | $\\neg C$ interpolante de $(B,A)$ |\n"
                         "|---|---|---|---|\n" + "\n".join(_lin))
    except Exception as _e:
        _out = mo.md(f"Erro a interpretar as fórmulas: `{_e}`")
    _out
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Interpolantes como aproximações superiores de $R_n$ e $U_m$

    Num SFOTS $\Sigma\equiv\langle X,I,T,E\rangle$, se $Q_{n,m}\equiv R_n\land(X_n=Y_m)\land U_m$ é `unsat`,
    toma-se

    $$
    A\equiv R_n\land(X_n=Y_m),\qquad B\equiv U_m .
    $$

    A única variável comum é $Y_m$; o interpolante $C(Y_m)$ verifica $R_n\to C\{Y_m/X_n\}$ e $U_m\land C$ `unsat`.
    Assim $C$ contém todos os estados acessíveis em $n$ passos e nenhum estado a partir do qual $E$ se atinge em $m$ passos.
    """)
    return


@app.cell
def _(z3):
    class SFOTS:
        def __init__(self, X, I, T, E):
            self.X, self.I, self.T, self.E = X, I, T, E
            self._c = {}

        def clone(self, p, i):
            if (p, i) not in self._c:
                self._c[(p, i)] = {v: z3.Const(f"{p}{i}.{v}", s) for v, s in self.X.items()}
            return self._c[(p, i)]

        def R(self, n):
            X = [self.clone("X", i) for i in range(n + 1)]
            return z3.And([self.I(X[0])] + [self.T(X[i], X[i + 1]) for i in range(n)])

        def U(self, m):
            Y = [self.clone("Y", j) for j in range(m + 1)]
            return z3.And([self.E(Y[0])] + [self.T(Y[j + 1], Y[j]) for j in range(m)])

    def subst(f, de, para):
        return z3.substitute(f, *[(de[v], para[v]) for v in de])

    def iguais(s, t):
        return z3.And([s[v] == t[v] for v in s])

    INT, BOOL = z3.IntSort(), z3.BoolSort()

    def _T_A(s, t):
        x, on, x_, on_ = s["x"], s["on"], t["x"], t["on"]
        return z3.Or(z3.And(on, x > 0, x_ == x - 1, on_ == on),
                     z3.And(on, x == 0, x_ == x, on_ == z3.Not(on)))

    def _T_euc(s, t):
        a, b, c, a_, b_, c_ = s["a"], s["b"], s["c"], t["a"], t["b"], t["c"]
        return z3.Or(z3.And(a == b, c == 0, a_ == a, b_ == b, c_ == 1),
                     z3.And(a > b, c == 0, a_ + b == a, b_ == b, c_ == 0),
                     z3.And(a < b, c == 0, b_ + a == b, a_ == a, c_ == 0),
                     z3.And(c == 1, c_ == 1, a_ == a, b_ == b))

    SISTEMAS = {
        "Exemplo A: contador com on/off": lambda: SFOTS(
            {"x": INT, "on": BOOL}, lambda s: z3.And(s["x"] > 0, s["on"]), _T_A,
            lambda s: z3.And(s["x"] != 0, z3.Not(s["on"]))),
        "Euclides, E: c = 1 ∧ a ≠ b": lambda: SFOTS(
            {"a": INT, "b": INT, "c": INT}, lambda s: z3.And(s["a"] > 0, s["b"] > 0, s["c"] == 0), _T_euc,
            lambda s: z3.And(s["c"] == 1, s["a"] != s["b"])),
        "Contador par: x ← x + 2, E: x = 7": lambda: SFOTS(
            {"x": INT}, lambda s: s["x"] == 0, lambda s, t: t["x"] == s["x"] + 2, lambda s: s["x"] == 7),
    }
    return SISTEMAS, iguais, subst


@app.cell
def _(INTERPOLANTES, SISTEMAS, mo):
    sis_ui = mo.ui.dropdown(options=list(SISTEMAS), value=list(SISTEMAS)[0], label="SFOTS")
    met_ui = mo.ui.dropdown(options=list(INTERPOLANTES), value=list(INTERPOLANTES)[0], label="interpolante")
    n_ui = mo.ui.slider(0, 4, value=1, label="n", show_value=True)
    m_ui = mo.ui.slider(0, 4, value=1, label="m", show_value=True)
    mo.vstack([mo.hstack([sis_ui, met_ui]), mo.hstack([n_ui, m_ui])])
    return m_ui, met_ui, n_ui, sis_ui


@app.cell
def _(INTERPOLANTES, SISTEMAS, iguais, m_ui, met_ui, mo, n_ui, sis_ui, subst, unsat, z3):
    _sf = SISTEMAS[sis_ui.value]()
    _n, _m = n_ui.value, m_ui.value
    _Xn, _Ym = _sf.clone("X", _n), _sf.clone("Y", _m)
    _A = z3.And(_sf.R(_n), iguais(_Xn, _Ym))
    _B = _sf.U(_m)
    if not unsat(_A, _B):
        _out = mo.md(f"$Q_{{{_n},{_m}}}$ é **satisfazível**: existe um traço de $I$ a $E$ com {_n + _m} transições.")
    else:
        _C = INTERPOLANTES[met_ui.value](_A, _B)
        _base = {v: z3.Const(v, s) for v, s in _sf.X.items()}
        _Cbase = subst(_C, _Ym, _base)
        _x0, _x1 = _sf.clone("P", 0), _sf.clone("P", 1)
        _inv = unsat(subst(_Cbase, _base, _x0), _sf.T(_x0, _x1), z3.Not(subst(_Cbase, _base, _x1)))
        # comprimentos menores do que n + m: Q_{k,0} ≡ R_k ∧ E(X_k)
        _curtos = [k for k in range(_n + _m) if not unsat(_sf.R(k), _sf.E(_sf.clone("X", k)))]
        if not _inv:
            _concl = "❌ — é preciso procurar um majorante (próximo notebook)"
        elif _curtos:
            _concl = f"✅ — mas há um traço de $I$ a $E$ com {_curtos[0]} transições: o SFOTS é inseguro"
        else:
            _concl = (f"✅ — logo $Q_{{n',m'}}$ é `unsat` para $n'\\ge {_n}$, $m'\\ge {_m}$; como os traços com menos de "
                      f"{_n + _m} transições também não chegam a $E$, o SFOTS é **seguro**")
        _out = mo.md(f"""
    $Q_{{{_n},{_m}}}$ é `unsat`. Interpolante ({met_ui.value}), escrito nas variáveis base:

    $C$ = `{_Cbase}`

    | condição | |
    |---|---|
    | $R_{{{_n}}}\\to C(X_{{{_n}}})$ | {'✅' if unsat(_sf.R(_n), z3.Not(subst(_C, _Ym, _Xn))) else '❌'} |
    | $U_{{{_m}}}\\land C(Y_{{{_m}}})$ unsat | {'✅' if unsat(_B, _C) else '❌'} |
    | $C$ é invariante de $T$ | {_concl} |
    """)
    _out
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Invariantes

    Usa-se de novo o FOTS do *Exemplo 1* do primeiro notebook: $X=\{x,y\}$, $I\equiv(x=0)\land(y=1)$,
    $T\equiv(x'=y)\land(y'=x+1)$. As noções de invariância, todas verificáveis com $\mathsf{SAT}$:

    | noção | tautologia | teste $\mathsf{SAT}$ |
    |---|---|---|
    | $P$ invariante | $P\land T\to P'$ | $\mathsf{SAT}(P\land T\land\neg P')=\emptyset$ |
    | $P$ $k$-invariante | $(P\land T)^k\to P^{k+1}$ | $\mathsf{SAT}(P^k\land T^k\land\neg P^{k+1})=\emptyset$ |
    | $P$ invariante relativo a $Q$ | $Q\land P\land T\to P'$ | $\mathsf{SAT}(Q\land P\land T\land\neg P')=\emptyset$ |
    | $P$ $n$-ário invariante para $F$ $(n{+}1)$-ário | $P\land F\to P'$ | $\mathsf{SAT}(P\land F\land\neg P')=\emptyset$ |

    A última linha generaliza as outras: com $P\leftarrow P^k$ e $F\leftarrow T^k$ obtém-se a $k$-invariância.
    """)
    return


@app.cell
def _(mo):
    Pinv_ui = mo.ui.text(value="x >= 0", label="P", full_width=True)
    Qinv_ui = mo.ui.text(value="y >= 0", label="Q (para a invariância relativa)", full_width=True)
    kinv_ui = mo.ui.slider(1, 5, value=2, label="k", show_value=True)
    mo.vstack([Pinv_ui, Qinv_ui, kinv_ui])
    return Pinv_ui, Qinv_ui, kinv_ui


@app.cell
def _(Pinv_ui, Qinv_ui, kinv_ui, mo, unsat, z3):
    _X = [{v: z3.Int(f"{v}_{i}") for v in "xy"} for i in range(8)]
    _amb = {n: getattr(z3, n) for n in ("And", "Or", "Not", "Implies", "If")}

    def _p(texto, i):
        return eval(texto, _amb, dict(_X[i]))

    def _T(i):
        return z3.And(_X[i + 1]["x"] == _X[i]["y"], _X[i + 1]["y"] == _X[i]["x"] + 1)

    def _pot(f, k, desl=0):
        """f^k a partir da posição desl: f(desl) ∧ f(desl+1) ∧ … ∧ f(desl+k-1)."""
        return z3.And([f(desl + i) for i in range(k)]) if k else z3.BoolVal(True)

    try:
        _k = kinv_ui.value
        _P = lambda i: _p(Pinv_ui.value, i)
        _Q = lambda i: _p(Qinv_ui.value, i)
        _r = {
            "P invariante": unsat(_P(0), _T(0), z3.Not(_P(1))),
            f"P {_k}-invariante": unsat(_pot(_P, _k), _pot(_T, _k), z3.Not(_pot(_P, _k + 1))),
            "P invariante relativo a Q": unsat(_Q(0), _P(0), _T(0), z3.Not(_P(1))),
            f"P^{_k} invariante para F = T^{_k}  (forma n-ária)": unsat(
                _pot(_P, _k), _pot(_T, _k), z3.Not(_pot(_P, _k, 1))),
            "Q invariante": unsat(_Q(0), _T(0), z3.Not(_Q(1))),
            "P ∧ Q invariante": unsat(_P(0), _Q(0), _T(0), z3.Not(z3.And(_P(1), _Q(1)))),
        }
        _out = mo.md("| teste | resultado |\n|---|---|\n"
                     + "\n".join(f"| {a} | {'✅' if b else '❌'} |" for a, b in _r.items())
                     + "\n\nNote que $(P^k)'$ é $P$ nas posições $1,\\dots,k$; juntamente com $P^k$ dá $P^{k+1}$, "
                       "por isso as linhas 2 e 4 coincidem.")
    except Exception as _e:
        _out = mo.md(f"Erro: `{_e}`")
    _out
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Com os valores iniciais: $x\ge0$ não é invariante (de $x\ge0$ nada se sabe sobre $y$, e $x'=y$), mas é
    2-invariante e é invariante **relativo** a $y\ge0$; por sua vez $y\ge0$ também não é invariante sozinho,
    mas a conjunção $x\ge0\land y\ge0$ já o é. A invariância relativa é a forma de "reforçar" um candidato
    com informação extra — exatamente o que faz o *strengthening* no PDR.

    **Invariantes de $T$ e de $B\equiv T^{-1}$.** $P$ é invariante de $T$ sse $\neg P$ é invariante de $B$,
    porque $\exists s,r\cdot P(s)\land T(s,r)\land\neg P(r)$ e
    $\exists s,r\cdot\neg P(r)\land B(r,s)\land\neg(\neg P(s))$ são a mesma fórmula.
    """)
    return


if __name__ == "__main__":
    app.run()
