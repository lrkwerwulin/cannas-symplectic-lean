import CannasHarness.CodexAIGCConnections

/-! Cannas da Silva §25.3, PDF p166 blocks b002–b003:
the actual smooth connection forms and their affine difference forms. -/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch25ConnectionAffine

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The space of actual connection forms for the given action. -/
abbrev ConnectionForms (ψ : SmoothAction D G E M) :=
  {A : LieValuedOneForm E M D // IsConnectionForm ψ A}

/-- Smooth Ad-equivariant forms annihilating the infinitesimal vertical directions. -/
structure IsDifferenceForm (ψ : SmoothAction D G E M) (a : LieValuedOneForm E M D) : Prop where
  smooth : ∀ p : M, ContDiffOn ℝ ∞ (LieValuedOneForm.inChart a p) (chartAt E p).target
  equivariant : ∀ (g : G) (p : M) (v : TangentSpace 𝓘(ℝ, E) p),
    let dg := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ.action g) p
    a (ψ.action g p) (dg v) = adjointAtOne (D := D) g (a p v)
  horizontal : ∀ (X : TangentSpace 𝓘(ℝ, D) (1 : G)) (p : M),
    a p (ψ.fundamental X p) = 0

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem inChart_add (A a : LieValuedOneForm E M D) (p : M) :
    LieValuedOneForm.inChart (A + a) p =
      LieValuedOneForm.inChart A p + LieValuedOneForm.inChart a p := by
  funext y
  ext v
  rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem inChart_sub (A a : LieValuedOneForm E M D) (p : M) :
    LieValuedOneForm.inChart (A - a) p =
      LieValuedOneForm.inChart A p - LieValuedOneForm.inChart a p := by
  funext y
  ext v
  rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem inChart_smul (r : ℝ) (a : LieValuedOneForm E M D) (p : M) :
    LieValuedOneForm.inChart (r • a) p = r • LieValuedOneForm.inChart a p := by
  funext y
  ext v
  rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, D) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem differenceForm_zero (ψ : SmoothAction D G E M) :
    IsDifferenceForm ψ 0 := by
  constructor
  · intro p
    change ContDiffOn ℝ ∞ (fun _ : E => (0 : E →L[ℝ] D)) (chartAt E p).target
    exact contDiffOn_const
  · intro g p v
    exact (ContinuousLinearMap.map_zero _).symm
  · intros
    rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, D) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem differenceForm_add (ψ : SmoothAction D G E M) {a b : LieValuedOneForm E M D}
    (ha : IsDifferenceForm ψ a) (hb : IsDifferenceForm ψ b) : IsDifferenceForm ψ (a + b) := by
  constructor
  · intro p
    rw [inChart_add]
    exact (ha.smooth p).add (hb.smooth p)
  · intro g p v
    dsimp only
    simp [ha.equivariant, hb.equivariant]
    exact (ContinuousLinearMap.map_add (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (fun h : G => g * h * g⁻¹) 1 : D →L[ℝ] D) _ _).symm
  · intro X p
    simp [ha.horizontal, hb.horizontal]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, D) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem differenceForm_smul (ψ : SmoothAction D G E M) {a : LieValuedOneForm E M D}
    (r : ℝ) (ha : IsDifferenceForm ψ a) : IsDifferenceForm ψ (r • a) := by
  constructor
  · intro p
    rw [inChart_smul]
    exact (ha.smooth p).const_smul r
  · intro g p v
    dsimp only
    simp [ha.equivariant]
    exact (ContinuousLinearMap.map_smul (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (fun h : G => g * h * g⁻¹) 1 : D →L[ℝ] D) _ _).symm
  · intro X p
    simp [ha.horizontal]

/-- The model vector space of chart-smooth horizontal Ad-equivariant forms. -/
def differenceForms (ψ : SmoothAction D G E M) : Submodule ℝ (LieValuedOneForm E M D) where
  carrier := {a | IsDifferenceForm ψ a}
  zero_mem' := differenceForm_zero ψ
  add_mem' := differenceForm_add ψ
  smul_mem' := fun r {x} hx => differenceForm_smul ψ r (a := x) hx

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, D) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem connection_add (ψ : SmoothAction D G E M) {A a : LieValuedOneForm E M D}
    (hA : IsConnectionForm ψ A) (ha : IsDifferenceForm ψ a) : IsConnectionForm ψ (A + a) := by
  constructor
  · intro p
    rw [inChart_add]
    exact (hA.smooth p).add (ha.smooth p)
  · intro g p v
    dsimp only
    simp [hA.equivariant, ha.equivariant]
    exact (ContinuousLinearMap.map_add (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (fun h : G => g * h * g⁻¹) 1 : D →L[ℝ] D) _ _).symm
  · intro X p
    simp [hA.vertical, ha.horizontal]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, D) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem connection_sub (ψ : SmoothAction D G E M) {A B : LieValuedOneForm E M D}
    (hA : IsConnectionForm ψ A) (hB : IsConnectionForm ψ B) : IsDifferenceForm ψ (A - B) := by
  constructor
  · intro p
    rw [inChart_sub]
    exact (hA.smooth p).sub (hB.smooth p)
  · intro g p v
    dsimp only
    simp [hA.equivariant, hB.equivariant]
    exact (ContinuousLinearMap.map_sub (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (fun h : G => g * h * g⁻¹) 1 : D →L[ℝ] D) _ _).symm
  · intro X p
    simp [hA.vertical, hB.vertical]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, D) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem connection_add_iff (ψ : SmoothAction D G E M) {A a : LieValuedOneForm E M D}
    (hA : IsConnectionForm ψ A) : IsConnectionForm ψ (A + a) ↔ IsDifferenceForm ψ a := by
  constructor
  · intro h
    simpa using connection_sub ψ h hA
  · exact connection_add ψ hA

def connectionFormsEquiv (ψ : SmoothAction D G E M) (A₀ : ConnectionForms ψ) :
    differenceForms ψ ≃ ConnectionForms ψ where
  toFun a := ⟨A₀.1 + a.1, connection_add ψ A₀.2 a.2⟩
  invFun A := ⟨A.1 - A₀.1, connection_sub ψ A.2 A₀.2⟩
  left_inv a := Subtype.ext (by dsimp; abel)
  right_inv A := Subtype.ext (by dsimp; abel)

/-- Translation of a connection by a smooth horizontal equivariant form. -/
instance connectionVAdd (ψ : SmoothAction D G E M) :
    VAdd (differenceForms ψ) (ConnectionForms ψ) where
  vadd a A := ⟨A.1 + a.1, connection_add ψ A.2 a.2⟩

/-- Subtraction of two connections is an actual horizontal equivariant form. -/
instance connectionVSub (ψ : SmoothAction D G E M) :
    VSub (differenceForms ψ) (ConnectionForms ψ) where
  vsub A B := ⟨A.1 - B.1, connection_sub ψ A.2 B.2⟩

/-- The connection forms are an affine space over the difference submodule
whenever they are nonempty. This is the usual vector-addition/subtraction
action, independent of any particular choice of reference connection. -/
@[implicit_reducible]
def connectionFormsTorsor (ψ : SmoothAction D G E M) (hne : Nonempty (ConnectionForms ψ)) :
    AddTorsor (differenceForms ψ) (ConnectionForms ψ) where
  nonempty := hne
  zero_vadd A := Subtype.ext (by change A.1 + 0 = A.1; exact add_zero _)
  add_vadd a b A := Subtype.ext (by change A.1 + (a.1 + b.1) = A.1 + b.1 + a.1; abel)
  vsub_vadd' A B := Subtype.ext (by change B.1 + (A.1 - B.1) = A.1; abel)
  vadd_vsub' a A := Subtype.ext (by change A.1 + a.1 - A.1 = a.1; abel)

#print axioms ConnectionForms
#print axioms IsDifferenceForm
#print axioms differenceForms
#print axioms connection_add
#print axioms connection_sub
#print axioms connection_add_iff
#print axioms connectionFormsEquiv
#print axioms connectionFormsTorsor

end CannasHarness.Smooth.Ch25ConnectionAffine
