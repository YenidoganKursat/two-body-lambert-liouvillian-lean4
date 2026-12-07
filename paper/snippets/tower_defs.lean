/-- Algebraic field extension predicate inside `(*@$\Omega$@*)`. -/
def AlgExtension (F G : Subfield (*@$\Omega$@*)) : Prop :=
  F (*@$\le$@*) G (*@$\wedge$@*) (*@$\forall$@*) z (*@$\in$@*) G, IsAlgebraic F z

/-- One permitted step in a Lambert--Liouvillian differential tower. -/
inductive AllowedStep (F G : Subfield (*@$\Omega$@*)) : Prop
  | alg : AlgExtension F G (*@$\to$@*) AllowedStep F G
  | gen (kind : StepKind) (g c : (*@$\Omega$@*)) :
      c (*@$\in$@*) F (*@$\to$@*)
      G = subfieldAdjoin F g (*@$\to$@*)
      (kind = .lambertLike (*@$\to$@*) 1 + g (*@$\neq$@*) 0) (*@$\to$@*)
      D g = c * stepQ kind g (*@$\to$@*)
      AllowedStep F G

/-- Arbitrary finite Lambert--Liouvillian differential tower starting from `D.constants`. -/
inductive Reachable : Subfield (*@$\Omega$@*) (*@$\to$@*) Prop
  | base : Reachable D.constants
  | next {F G : Subfield (*@$\Omega$@*)} : Reachable F (*@$\to$@*) AllowedStep D F G (*@$\to$@*) Reachable G

