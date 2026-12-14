import CannasHarness.Chapter30ActualTransverseCompleteFlow
import CannasHarness.Chapter30ActualRankOneRawOriginalPrincipalCharts

/-! Pass the original rank-one moment to the actual signed physical
clock by a genuine affine homeomorphism of the full dual target. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualTransverseTube
open Ch30ActualRankOneRechart Ch30ActualFreeOriginalReduction Ch30ActualPhaseHaar
open Ch30ActualSliceLevelAtlas Ch30ActualFreePhaseReduction CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "B" => (actualStockMarkedPhaseBasis (I:=K))
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance actualTubeOriginalStockCharts : ChartedSpace D G := standardCircleProductChartedSpace K

/-- Evaluation precisely on the original period-one marked generator
is an actual homeomorphism of the entire rank-one dual, not an
unproved properness assumption on a scalar component. -/
def actualRankOneOriginalPhysicalDual : TD ≃ₜ ℝ where
  toFun q := q (B default)
  invFun r := r • (actualRankOneMarkedRealLinearEquiv (I:=K)).toContinuousLinearMap
  left_inv q := by
    apply ContinuousLinearMap.coe_injective
    exact (show (q (B default) •
        (actualRankOneMarkedRealLinearEquiv (I:=K)).toContinuousLinearMap : TD).toLinearMap =
        q.toLinearMap from (B).ext (fun k=>by
      have hk : k=default := Subsingleton.elim _ _
      subst k
      change q (B default) * actualRankOneMarkedRealLinearEquiv (I:=K) (B default)=q (B default)
      rw [actual_rank_one_marked_basis_real_one,mul_one]))
  right_inv r := by
    change r * actualRankOneMarkedRealLinearEquiv (I:=K) (B default)=r
    rw [actual_rank_one_marked_basis_real_one,mul_one]
  continuous_toFun := (ContinuousLinearMap.apply ℝ ℝ (B default)).continuous
  continuous_invFun := continuous_id.smul continuous_const

def actualRankOneOriginalCenteredDual (c : TD) : TD≃ₜℝ :=
  actualRankOneOriginalPhysicalDual.trans (Homeomorph.subRight (c (B default)))

theorem actual_rank_one_original_centered_dual_apply (q c : TD) :
    actualRankOneOriginalCenteredDual c q=q (B default)-c (B default) := rfl

variable {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)

def actualRankOneOriginalCenteredClock (μ : M→TD) (c : TD) : M→ℝ :=
  actualRankOneOriginalCenteredDual c ∘ μ

local notation "ν" => actualRankOneOriginalCenteredClock μ c

include hμ in
theorem actual_rank_one_original_tube_clock_smooth : ContMDiff IS IR ∞ ν := by
  have he : ContDiff ℝ ∞ (fun q : TD=>q (B default)-c (B default)) :=
    (ContinuousLinearMap.apply ℝ ℝ (B default)).contDiff.sub contDiff_const
  exact he.contMDiff.comp hμ.smooth

omit [IsManifold IS ∞ M] in
theorem actual_rank_one_original_tube_clock_proper (hP : IsProperMap μ) : IsProperMap ν :=
  (actualRankOneOriginalCenteredDual c).isProperMap.comp hP

omit [TopologicalSpace M] [ChartedSpace ES M] [IsManifold IS ∞ M] in
theorem actual_rank_one_original_tube_clock_level (x : M) (t : ℝ) :
    ν x=t ↔ μ x=(actualRankOneOriginalCenteredDual c).symm t :=
  (actualRankOneOriginalCenteredDual c).toEquiv.apply_eq_iff_eq_symm_apply

omit [TopologicalSpace M] [ChartedSpace ES M] [IsManifold IS ∞ M] in
theorem actual_rank_one_original_tube_clock_zero (x : M) : ν x=0 ↔ μ x=c := by
  have h0 : actualRankOneOriginalCenteredDual c c=0 := sub_self _
  change actualRankOneOriginalCenteredDual c (μ x)=0 ↔ μ x=c
  rw [← h0]
  exact (actualRankOneOriginalCenteredDual c).injective.eq_iff

include hμ in
theorem actual_rank_one_original_tube_clock_action (g : G) (x : M) : ν (ψ.action g x)=ν x :=
  congrArg (actualRankOneOriginalCenteredDual c)
    (actual_original_phase_moment_action_invariant ψ w μ hμ g x)

include hμ in
theorem actual_rank_one_original_tube_clock_jet (x : M) :
    actualTubeScalarDerivative (E:=ES) ν x =
      (ContinuousLinearMap.apply ℝ ℝ (B default)).comp (show ES→L[ℝ]TD from mfderiv IS Iμ μ x) := by
  let A := ContinuousLinearMap.apply ℝ ℝ (B default)
  have he : HasFDerivAt (fun q : TD=>q (B default)-c (B default)) A (μ x) :=
    A.hasFDerivAt.sub_const _
  exact (he.hasMFDerivAt.comp x (hμ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

include hμ in
theorem actual_rank_one_original_tube_clock_regular_iff (x : M) :
    Surjective (actualTubeScalarDerivative (E:=ES) ν x) ↔
      Surjective (show ES→L[ℝ]TD from mfderiv IS Iμ μ x) := by
  rw [actual_rank_one_original_tube_clock_jet hμ c]
  let Dμ : ES→L[ℝ]TD := mfderiv IS Iμ μ x
  let a : TD≃ₜℝ := actualRankOneOriginalPhysicalDual
  change Surjective (a ∘ Dμ) ↔ Surjective Dμ
  constructor
  · intro h t
    obtain ⟨v,hv⟩ := h (a t)
    exact ⟨v,a.injective hv⟩
  · intro h
    exact a.surjective.comp h

include hμ in
/-- No sign correction: differentiation of the actual shifted origin
retains the book's left-action positive period-one generator. -/
theorem actual_rank_one_original_tube_clock_left_hamiltonian (x : M) (v : ES) :
    actualTubeScalarDerivative (E:=ES) ν x v =
      Form.eval₂ w.form x (ψ.fundamental (B default) x) v := by
  rw [actual_rank_one_original_tube_clock_jet hμ c]
  let A := ContinuousLinearMap.apply ℝ ℝ (B default)
  have hE : HasFDerivAt (fun q : TD=>q (B default)) A (μ x) := A.hasFDerivAt
  let j : ES→L[ℝ]TD := mfderiv IS Iμ μ x
  have h := (hE.hasMFDerivAt.comp x (hμ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  change (mfderiv IS IR (fun y : M=>μ y (B default)) x : ES→L[ℝ]ℝ)=A.comp j at h
  change (A.comp j) v=_
  rw [←h]
  exact hμ.hamiltonian (B default) x v

#print axioms actualRankOneOriginalCenteredDual
#print axioms actual_rank_one_original_tube_clock_proper
#print axioms actual_rank_one_original_tube_clock_zero
#print axioms actual_rank_one_original_tube_clock_action
#print axioms actual_rank_one_original_tube_clock_regular_iff
#print axioms actual_rank_one_original_tube_clock_left_hamiltonian
end CannasHarness.Smooth.Ch30ActualTransverseTube
