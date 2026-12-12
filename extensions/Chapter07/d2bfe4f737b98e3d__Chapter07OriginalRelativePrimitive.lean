import CannasHarness.Chapter09ActualTubularContraction
import CannasHarness.Chapter06RelativePoincareComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07OriginalRelativePrimitive
open Ch09ActualTubularContraction
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
variable {k : ℕ}

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
omit [IsManifold IE ∞ M] in
theorem globally_smooth_locally (w : Form E M k) (hw : w.IsSmooth) (U : Set M) :
    Form.IsSmoothOn w U := fun p=>(hw p).mono inter_subset_left

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
omit [IsManifold IE ∞ M] in
theorem globally_closed_exterior (w : Form E M k) (hw : w.IsClosed) (p : M) :
    w.exteriorDerivative p=0 := by
  change (extDerivWithin (w.inChart p) (chartAt E p).target (chartAt E p p)).compContinuousLinearMap
    (show E→L[ℝ]E from mfderiv IE IE (chartAt E p) p)=0
  rw [hw p (chartAt E p p) ((chartAt E p).map_source (mem_chart_source E p))]
  ext vs
  rfl

/-- Actual positive-degree relative primitive from original geometric
and differential-form hypotheses only. Neither a tube, a contraction
nor a primitive is provided. The output vanishes as the ENTIRE
ambient k-form fibre, not only on tangent vectors to the submanifold. -/
theorem relative_primitive_from_original [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w : Form E M (k+1))
    (hw : w.IsSmooth) (hc : w.IsClosed) (hz : ∀ q : N,w (S.inclusion q)=0) :
    ∃ (U : Set M) (α : Form E M k),
      SmoothlyRetractsTo S U ∧ Form.IsSmoothOn α U ∧
      (∀ p∈U,α.exteriorDerivative p=w p) ∧
      ∀ q : N,α (S.inclusion q)=0 := by
  obtain ⟨U,hU⟩ := exists_original_tubular_retraction S
  have hrestrict : (Form.pullback (E := F) S.inclusion w : Form F N (k+1))=0 := by
    funext q
    change (w (S.inclusion q)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,F) IE S.inclusion q)=0
    rw [hz q]
    ext vs
    rfl
  obtain ⟨α,hα,hd,hzero⟩ := Ch06RelativePoincareComplete.proposition_6_8 S U w hU
    (globally_smooth_locally w hw U) (fun p _=>globally_closed_exterior w hc p) hrestrict
  exact ⟨U,α,hU,hα,hd,hzero⟩

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
omit [IsManifold IE ∞ M] in
theorem difference_inChart (w₀ w₁ : Form E M k) (p : M) :
    (w₁-w₀).inChart p=w₁.inChart p-w₀.inChart p := by
  ext y vs
  rfl

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
omit [IsManifold IE ∞ M] in
theorem difference_smooth (w₀ w₁ : Form E M k) (h₀ : w₀.IsSmooth) (h₁ : w₁.IsSmooth) :
    (w₁-w₀).IsSmooth := by
  intro p
  rw [difference_inChart]
  exact (h₁ p).sub (h₀ p)

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
omit [IsManifold IE ∞ M] in
theorem difference_closed (w₀ w₁ : Form E M k)
    (hs₀ : w₀.IsSmooth) (hs₁ : w₁.IsSmooth)
    (hc₀ : w₀.IsClosed) (hc₁ : w₁.IsClosed) : (w₁-w₀).IsClosed := by
  intro p y hy
  have hU : UniqueDiffWithinAt ℝ (chartAt E p).target y :=
    (chartAt E p).open_target.uniqueDiffWithinAt hy
  have h₀ : DifferentiableWithinAt ℝ (w₀.inChart p) (chartAt E p).target y :=
    (hs₀ p y hy).differentiableWithinAt (by simp)
  have h₁ : DifferentiableWithinAt ℝ (w₁.inChart p) (chartAt E p).target y :=
    (hs₁ p y hy).differentiableWithinAt (by simp)
  rw [difference_inChart]
  change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)
    (fderivWithin ℝ (w₁.inChart p-w₀.inChart p) (chartAt E p).target y)=0
  rw [fderivWithin_sub hU h₁ h₀,map_sub]
  change extDerivWithin (w₁.inChart p) (chartAt E p).target y-
    extDerivWithin (w₀.inChart p) (chartAt E p).target y=0
  rw [hc₁ p y hy,hc₀ p y hy,sub_self]

/-- Original 7.4, proof step1, with its exact sign and full ambient
vanishing. This is NOT the final relative Moser diffeomorphism:
uniform nondegeneracy, local field integration and transport remain. -/
theorem exists_relative_moser_primitive [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ (U : Set M) (α : Form E M 1),
      SmoothlyRetractsTo S U ∧ Form.IsSmoothOn α U ∧
      (∀ p∈U,α.exteriorDerivative p=(w₁.form-w₀.form) p) ∧
      ∀ q : N,α (S.inclusion q)=0 := by
  apply relative_primitive_from_original S (w₁.form-w₀.form)
    (difference_smooth w₀.form w₁.form w₀.isSymplectic.1 w₁.isSymplectic.1)
    (difference_closed w₀.form w₁.form w₀.isSymplectic.1 w₁.isSymplectic.1
      w₀.isSymplectic.2.1 w₁.isSymplectic.2.1)
  intro q
  change w₁.form (S.inclusion q)-w₀.form (S.inclusion q)=0
  rw [heq q,sub_self]

#print axioms globally_closed_exterior
#print axioms relative_primitive_from_original
#print axioms difference_smooth
#print axioms difference_closed
#print axioms exists_relative_moser_primitive
end CannasHarness.Smooth.Ch07OriginalRelativePrimitive
