/-- Syntax of arbitrary finite unary closed-form Lambert--Liouvillian expressions over `C`. -/
inductive LLWExpr (C : Type*)
  | const (c : C)
  | var
  | add (e(*@$_1$@*) e(*@$_2$@*) : LLWExpr C)
  | sub (e(*@$_1$@*) e(*@$_2$@*) : LLWExpr C)
  | neg (e : LLWExpr C)
  | mul (e(*@$_1$@*) e(*@$_2$@*) : LLWExpr C)
  | div (e(*@$_1$@*) e(*@$_2$@*) : LLWExpr C)
  | algRoot (n : (*@$\mathbb{N}$@*)) (coeffs : Fin (n + 1) (*@$\to$@*) LLWExpr C)
  | prim (e : LLWExpr C)
  | exp (e : LLWExpr C)
  | expInt (e : LLWExpr C)
  | log (e : LLWExpr C)
  | lambertW (e : LLWExpr C)
  | wrightOmega (e : LLWExpr C)

