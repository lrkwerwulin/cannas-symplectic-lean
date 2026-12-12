import CannasHarness.Chapter28ActualBookFullGroupBasicComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff BigOperators
namespace RawActualBookFullGroupBasicComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Chapter28ActualHamiltonianComparisonInvariant
open CannasHarness.Chapter28ActualBookFullGroupBasicComparison

abbrev Axes := Unit⊕Unit
abbrev G := Axes→Circle
abbrev D := CircleProductModel Axes
local instance rawAtlas : ChartedSpace D G := standardCircleProductChartedSpace Axes

def actualFirstAxisH : Subgroup G where
  carrier := {g|g (Sum.inr ())=1}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a (Sum.inr ())*b (Sum.inr ())=1
    rw [show a (Sum.inr ())=1 from ha,show b (Sum.inr ())=1 from hb,one_mul]
  inv_mem' := by
    intro a ha
    change (a (Sum.inr ()))⁻¹=1
    rw [show a (Sum.inr ())=1 from ha,inv_one]

def rawFirstAxisCharacter : actualFirstAxisH≃*(Unit→Circle) where
  toFun h j := h.val (Sum.inl j)
  invFun a := ⟨Sum.elim a (fun _↦1),rfl⟩
  left_inv h := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr i => cases i; exact h.property.symm
  right_inv a := rfl
  map_mul' a b := rfl

theorem raw_actual_full_group_first_axis_split (g:G) :
    ∃(l:Unit→Circle)(h:actualFirstAxisH),
      actualBookStockFreeMonomial (Pi.basisFun ℤ Axes) l*h.val=g := by
  classical
  apply actualBookFullAmbientFactorization (Pi.basisFun ℤ Axes) (Pi.basisFun ℝ Axes)
    _ actualFirstAxisH rawFirstAxisCharacter (Equiv.refl Unit) _ g
  · intro a
    funext i
    change (((Pi.basisFun ℤ Axes) a i:ℤ):ℝ)=(Pi.basisFun ℝ Axes) a i
    by_cases h:i=a
    · subst i
      simp [Pi.basisFun_apply]
    · simp [Pi.basisFun_apply,Pi.single_eq_of_ne h]
  · intro a
    funext i
    change (Sum.elim a (fun _ :Unit↦(1:Circle))) i=
      ∏j:Unit,(a j)^((Pi.basisFun ℤ Axes) (Sum.inl j) i)
    cases i with
    | inl i =>
      cases i
      simp [Pi.basisFun_apply]
    | inr i =>
      cases i
      simp [Pi.basisFun_apply]

theorem raw_literal_stock_native_difference_is_basic
    {E F M N:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    (ψ₀:SmoothAction D G E M) (ψ₁:SmoothAction D G F N)
    (η₀:SymplecticForm E M) (η₁:SymplecticForm F N)
    (μ₀:M→D→L[ℝ]ℝ) (μ₁:N→D→L[ℝ]ℝ)
    (hs₀:ψ₀.IsSymplectic η₀) (hs₁:ψ₁.IsSymplectic η₁)
    (hm₀:IsMomentMap ψ₀ η₀ μ₀) (hm₁:IsMomentMap ψ₁ η₁ μ₁)
    (C:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M N ∞)
    (hEq:∀g:G,∀x∈C.source,ψ₀.action g x∈C.source ∧ C (ψ₀.action g x)=ψ₁.action g (C x))
    (hM:∀x∈C.source,μ₁ (C x)=μ₀ x) :
    let Δ := Form.pullback (C:M→N) η₁.form-η₀.form
    (∀x∈C.source,∀u:D,∀v:E,Form.eval₂ Δ x (ψ₀.fundamental u x) v=0) ∧
    ∀g:G,∀x∈C.source,∀u v:E,
      let A : E→L[ℝ]E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ₀.action g) x
      Form.eval₂ Δ (ψ₀.action g x) (A u) (A v)=Form.eval₂ Δ x u v := by
  exact ⟨fun x hx u v↦actualHamiltonianComparisonDifference_horizontal ψ₀ η₀ μ₀ hm₀ ψ₁ η₁ μ₁ hm₁
    C (fun g x hx↦(hEq g x hx).2) hM x hx u v,
    actualHamiltonianComparisonDifference_invariant ψ₀ η₀ hs₀ ψ₁ η₁ hs₁ C hEq⟩

#print axioms actualBookAmbientPeriodization_surjective
#print axioms actualBookFullAmbientFactorization
#print axioms actualHamiltonianComparison_fundamental
#print axioms actualLocalPullback_eval₂
#print axioms actualHamiltonianComparisonDifference_horizontal
#print axioms actualNativeSmoothActionElementDiffeomorphism
#print axioms actualHamiltonianComparisonDifference_invariant
#print axioms exists_actualBookFullGroupBasicComparison
#print axioms raw_actual_full_group_first_axis_split
#print axioms raw_literal_stock_native_difference_is_basic
end RawActualBookFullGroupBasicComparison
