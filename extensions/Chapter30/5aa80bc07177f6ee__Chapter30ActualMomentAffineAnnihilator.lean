import CannasHarness.Chapter30ActualCommonInfinitesimalStabilizer
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The minimal affine support of the native moment image is
identified exactly by finite-dimensional double annihilation:
the common infinitesimal stabilizer supplies its whole normal
space, not an arbitrarily chosen null hyperplane. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
noncomputable section
open Set Function Filter Topology Manifold Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualAffineSupport
variable {D M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "TD" => (D→L[ℝ]ℝ)

/-- The actual minimal affine subspace spanned by the whole
original moment image. -/
def actualMomentAffineSpan (μ : M→TD) : AffineSubspace ℝ TD :=
  affineSpan ℝ (range μ)

theorem actual_moment_mem_affineSpan (μ : M→TD) (p : M) :
    μ p∈actualMomentAffineSpan μ :=
  subset_affineSpan ℝ _ (mem_range_self p)

theorem actual_moment_affineSpan_minimal (μ : M→TD) (A : AffineSubspace ℝ TD)
    (h : range μ⊆A) : actualMomentAffineSpan μ≤A :=
  affineSpan_le.mpr h

variable [FiniteDimensional ℝ D]

/-- Use the actual coefficients of the continuous dual, not an
independently chosen basis or metric. -/
def actualMomentAlgebraicDual : TD ≃ₗ[ℝ] Module.Dual ℝ D :=
  LinearMap.toContinuousLinearMap.symm

@[simp]
theorem actual_moment_algebraic_dual_apply (a : TD) (x : D) :
    actualMomentAlgebraicDual a x=a x := rfl

variable {G E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ITD" => 𝓘(ℝ,TD)

section Connected
variable [PreconnectedSpace M] [Nonempty M]

theorem actual_moment_affine_direction_coannihilator
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (mu : M → (D →L[ℝ] ℝ)) (hm : IsMomentMap ψ w mu) :
    ((actualMomentAffineSpan mu).direction.map
      (actualMomentAlgebraicDual (D:=D)).toLinearMap).dualCoannihilator=
      actualCommonInfinitesimalStabilizer ψ := by
  let p₀ : M := Classical.choice inferInstance
  let P := (actualMomentAffineSpan mu).direction
  let L := actualMomentAlgebraicDual (D:=D)
  have hP : P=Submodule.span ℝ (range fun p => mu p-mu p₀) := by
    change (affineSpan ℝ (range mu)).direction=_
    rw [direction_affineSpan]
    exact vectorSpan_range_eq_span_range_vsub_right ℝ mu p₀
  ext X
  rw [Submodule.mem_dualCoannihilator,
    actual_common_infinitesimal_stabilizer_iff_constant_moment ψ w mu hm X p₀]
  constructor
  · intro h p
    have hz : mu p-mu p₀∈P := hP.symm ▸ Submodule.subset_span (mem_range_self p)
    have hEval := h (L (mu p-mu p₀)) (Submodule.mem_map_of_mem hz)
    change mu p X-mu p₀ X=0 at hEval
    exact sub_eq_zero.mp hEval
  · intro h a ha
    obtain ⟨q,hq,rfl⟩ := ha
    change q X=0
    let e : TD→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ X
    have hker : P≤LinearMap.ker e.toLinearMap := by
      rw [hP,Submodule.span_le]
      rintro _ ⟨p,rfl⟩
      change mu p X-mu p₀ X=0
      exact sub_eq_zero.mpr (h p)
    exact hker hq

theorem actual_moment_affine_direction_eq_annihilator
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (mu : M → (D →L[ℝ] ℝ)) (hm : IsMomentMap ψ w mu) :
    (actualMomentAffineSpan mu).direction.map
      (actualMomentAlgebraicDual (D:=D)).toLinearMap =
        (actualCommonInfinitesimalStabilizer ψ).dualAnnihilator := by
  rw [←actual_moment_affine_direction_coannihilator ψ w mu hm,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

/-- The literal affine-span is the whole original ambient dual
if and only if the common infinitesimal stabilizer is zero. -/
theorem actual_moment_full_affine_span_iff
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (mu : M → (D →L[ℝ] ℝ)) (hm : IsMomentMap ψ w mu) :
    actualMomentAffineSpan mu=⊤ ↔ actualCommonInfinitesimalStabilizer ψ=⊥ := by
  let p₀ : M := Classical.choice inferInstance
  let P := (actualMomentAffineSpan mu).direction
  let L := actualMomentAlgebraicDual (D:=D)
  have hI : Injective (Submodule.map L.toLinearMap) := Submodule.map_injective_of_injective L.injective
  have ht : (⊤ : Submodule ℝ TD).map L.toLinearMap=⊤ := by
    rw [Submodule.map_top,LinearMap.range_eq_top]
    exact L.surjective
  have hA : P.map L.toLinearMap=(actualCommonInfinitesimalStabilizer ψ).dualAnnihilator :=
    actual_moment_affine_direction_eq_annihilator ψ w mu hm
  rw [←AffineSubspace.direction_eq_top_iff_of_nonempty ⟨mu p₀,actual_moment_mem_affineSpan mu p₀⟩]
  change P=⊤ ↔ _
  constructor
  · intro hp
    apply (Subspace.dualAnnihilator_inj).mp
    rw [Submodule.dualAnnihilator_bot,←hA,hp,ht]
  · intro hk
    apply hI
    rw [hA,hk,Submodule.dualAnnihilator_bot,ht]

/-- The numerical codimension is precisely the dimension of the
invisible Lie directions, for the genuine moment affine span. -/
theorem actual_moment_affine_dimension_add_invisible
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (mu : M → (D →L[ℝ] ℝ)) (hm : IsMomentMap ψ w mu) :
    Module.finrank ℝ (actualCommonInfinitesimalStabilizer ψ)+
      Module.finrank ℝ (actualMomentAffineSpan mu).direction=Module.finrank ℝ D := by
  let L := actualMomentAlgebraicDual (D:=D)
  let e := L.ofSubmodules (actualMomentAffineSpan mu).direction
    (actualCommonInfinitesimalStabilizer ψ).dualAnnihilator
    (actual_moment_affine_direction_eq_annihilator ψ w mu hm)
  rw [e.finrank_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

/-- Actual original derivatives have image in the same canonical
direction, even at nonregular points. -/
theorem actual_moment_derivative_mem_affine_direction
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (mu : M → (D →L[ℝ] ℝ)) (hm : IsMomentMap ψ w mu) (p : M) (v : E) :
    (show E→L[ℝ]TD from mfderiv IE ITD mu p) v∈(actualMomentAffineSpan mu).direction := by
  let L := actualMomentAlgebraicDual (D:=D)
  let a := (show E→L[ℝ]TD from mfderiv IE ITD mu p) v
  have ha : L a∈(actualCommonInfinitesimalStabilizer ψ).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    change a x=0
    calc
      _=(show E→L[ℝ]ℝ from mfderiv IE 𝓘(ℝ,ℝ) (fun q => mu q x) p) v :=
        (actual_moment_height_derivative_eval ψ w mu hm x p v).symm
      _=Form.eval₂ w.form p (ψ.fundamental x p) v:=hm.hamiltonian x p v
      _=0 := by
        rw [(actual_mem_common_infinitesimal_stabilizer ψ x).mp hx p]
        exact (w.form p).map_coord_zero (i:=0) rfl
  rw [←actual_moment_affine_direction_eq_annihilator ψ w mu hm] at ha
  obtain ⟨q,hq,he⟩ := ha
  change a∈(actualMomentAffineSpan mu).direction
  exact (L.injective he) ▸ hq

/-- Invisible directions preclude any attained regular value in
the ambient dual. This is not a statement about unattained values. -/
theorem actual_moment_no_surjective_derivative_of_invisible
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (mu : M → (D →L[ℝ] ℝ)) (hm : IsMomentMap ψ w mu)
    (h : actualCommonInfinitesimalStabilizer ψ≠⊥) (p : M) :
    ¬Surjective (show E→L[ℝ]TD from mfderiv IE ITD mu p) := by
  intro hs
  have htop : (actualMomentAffineSpan mu).direction=⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro a
    obtain ⟨v,rfl⟩ := hs a
    exact actual_moment_derivative_mem_affine_direction ψ w mu hm p v
  apply h ((actual_moment_full_affine_span_iff ψ w mu hm).mp ?_)
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨mu p,actual_moment_mem_affineSpan mu p⟩).mp htop

end Connected

#print axioms actual_moment_affineSpan_minimal
#print axioms actual_moment_affine_direction_eq_annihilator
#print axioms actual_moment_full_affine_span_iff
#print axioms actual_moment_affine_dimension_add_invisible
#print axioms actual_moment_derivative_mem_affine_direction
#print axioms actual_moment_no_surjective_derivative_of_invisible
end CannasHarness.Smooth.Ch30ActualAffineSupport
