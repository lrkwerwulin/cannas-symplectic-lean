import CannasHarness.Chapter30ActualOriginalClopenComparison
import CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen

/-! The original Hamiltonian comparison has a covector-valued locally
constant error on the entire original open. Its zero set is clopen and
invariant for the exact original (G) action, without connectedness. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30OriginalMomentComparison
open CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen
open CannasHarness.Chapter28NativeChartDifferentialConstancy

variable {D G E F M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D →L[ℝ] ℝ)

section Difference
variable (U : Opens M) (f : U→N) (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ)

def actualNativeMomentComparisonDifference (x : U) : D →L[ℝ] ℝ :=
  ν (f x) - μ x.val

def actualNativeMomentEqualLocus : Set U := {x | ν (f x) = μ x.val}

end Difference

section Matching
/-- Locally constant full Lie-dual error on the original open; the
old literal scalar native derivative identity is used unchanged.
Equalities are not derived from a global connectedness assumption. -/
theorem actual_original_momentComparisonDifference_locallyConstant
    (a : SmoothAction D G E M) (b : SmoothAction D G F N)
  (U : Opens M) (hU : ∀ (g : G) (x : U), a.action g x.val ∈ U)
  (f : U→N)
  (hf : ContMDiff IM IN ∞ f)
  (he : ∀ (g : G) (x : U), f (actualInvariantOpenOrbit a U hU x g) = b.action g (f x))
  (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
  (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ)
  (hμ : IsMomentMap a Ω μ) (hν : IsMomentMap b Ψ ν)
  (hForm : Form.pullback (E:=E) (F:=F) f Ψ.form =
    Form.pullback (E:=E) (F:=E) (Subtype.val : U→M) Ω.form) :
    IsLocallyConstant (actualNativeMomentComparisonDifference U f μ ν) := by
  let d := actualNativeMomentComparisonDifference U f μ ν
  have hνf : ContMDiff IM ID ∞ (ν ∘ f) := hν.smooth.comp hf
  have hμj : ContMDiff IM ID ∞ (μ ∘ (Subtype.val : U→M)) :=
    hμ.smooth.comp contMDiff_subtype_val
  have hS : ContMDiff IM ID ∞ d := hνf.sub hμj
  apply actualNativeLocallyConstant_of_mfderiv_zero d (hS.of_le (by simp))
  intro x
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro v
  let L : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  let f₁ : U→ℝ := fun y ↦ ν (f y) v
  let f₀ : U→ℝ := fun y ↦ μ y.val v
  have h₁ : ContMDiff IM IR ∞ f₁ := L.contDiff.contMDiff.comp hνf
  have h₀ : ContMDiff IM IR ∞ f₀ := L.contDiff.contMDiff.comp hμj
  have hScalar : (mfderiv IM IR f₁ x : E→L[ℝ]ℝ) = mfderiv IM IR f₀ x :=
    actualInvariantOpenComparisonMoment_mfderiv a b U hU f hf he Ω Ψ μ ν hμ hν hForm x v
  have hDiff : (mfderiv IM IR (L ∘ d) x : E→L[ℝ]ℝ) = 0 := by
    change (mfderiv IM IR (f₁-f₀) x : E→L[ℝ]ℝ) = 0
    rw [mfderiv_sub (h₁.mdifferentiableAt (by simp)) (h₀.mdifferentiableAt (by simp)), hScalar, sub_self]
  have hComp : HasMFDerivAt IM IR (L ∘ d) x (L.comp (mfderiv IM ID d x)) :=
    L.hasMFDerivAt.comp x (hS.mdifferentiableAt (by simp)).hasMFDerivAt
  have heval := congrArg (fun A : E→L[ℝ]ℝ ↦ A w) (hComp.mfderiv.symm.trans hDiff)
  exact heval

/-- The moment map equality locus on the true original open is clopen. -/
theorem actual_original_momentEqualLocus_isClopen
    (a : SmoothAction D G E M) (b : SmoothAction D G F N)
  (U : Opens M) (hU : ∀ (g : G) (x : U), a.action g x.val ∈ U)
  (f : U→N)
  (hf : ContMDiff IM IN ∞ f)
  (he : ∀ (g : G) (x : U), f (actualInvariantOpenOrbit a U hU x g) = b.action g (f x))
  (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
  (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ)
  (hμ : IsMomentMap a Ω μ) (hν : IsMomentMap b Ψ ν)
  (hForm : Form.pullback (E:=E) (F:=F) f Ψ.form =
    Form.pullback (E:=E) (F:=E) (Subtype.val : U→M) Ω.form) :
    IsClopen (actualNativeMomentEqualLocus U f μ ν) :=
  actual_agreement_isClopen (fun x : U ↦ ν (f x)) (fun x : U ↦ μ x.val)
    (actual_original_momentComparisonDifference_locallyConstant a b U hU f hf he Ω Ψ μ ν hμ hν hForm)

variable (a : SmoothAction D G E M) (b : SmoothAction D G F N)
  (U : Opens M) (hU : ∀ (g : G) (x : U), a.action g x.val ∈ U)
  (f : U→N)
  (he : ∀ (g : G) (x : U), f (actualInvariantOpenOrbit a U hU x g) = b.action g (f x))
  (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
  (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ)
  (hμ : IsMomentMap a Ω μ) (hν : IsMomentMap b Ψ ν)

include he hμ hν in
/-- Under the actual action the difference transforms by the original
coadjoint rule, retaining disconnected and nonabelian groups. -/
theorem actual_original_momentComparisonDifference_action (g : G) (x : U) (v : D) :
    actualNativeMomentComparisonDifference U f μ ν (actualInvariantOpenOrbit a U hU x g) v =
      actualNativeMomentComparisonDifference U f μ ν x (adjointAtOne (D:=D) g⁻¹ v) := by
  change ν (f (actualInvariantOpenOrbit a U hU x g)) v - μ (a.action g x.val) v =
    ν (f x) (adjointAtOne (D:=D) g⁻¹ v) - μ x.val (adjointAtOne (D:=D) g⁻¹ v)
  rw [he g x,hν.equivariant,hμ.equivariant]

include he hμ hν in
/-- Literal invariance of the whole equality locus, using the true
original inverse action in the reverse direction. -/
theorem actual_original_momentEqualLocus_invariant (g : G) (x : U) :
    actualInvariantOpenOrbit a U hU x g ∈ actualNativeMomentEqualLocus U f μ ν ↔
      x ∈ actualNativeMomentEqualLocus U f μ ν := by
  have hF (k : G) (y : U) (hy : y ∈ actualNativeMomentEqualLocus U f μ ν) :
      actualInvariantOpenOrbit a U hU y k ∈ actualNativeMomentEqualLocus U f μ ν := by
    change ν (f y) = μ y.val at hy
    apply ContinuousLinearMap.ext
    intro v
    apply sub_eq_zero.mp
    change actualNativeMomentComparisonDifference U f μ ν (actualInvariantOpenOrbit a U hU y k) v = 0
    rw [actual_original_momentComparisonDifference_action a b U hU f he Ω Ψ μ ν hμ hν k y v]
    simp only [actualNativeMomentComparisonDifference,hy,sub_self,zero_apply]
  refine ⟨fun hx ↦ ?_, hF g x⟩
  have hr := hF g⁻¹ (actualInvariantOpenOrbit a U hU x g) hx
  have key : actualInvariantOpenOrbit a U hU (actualInvariantOpenOrbit a U hU x g) g⁻¹ = x := by
    apply Subtype.ext
    change a.action g⁻¹ (a.action g x.val) = x.val
    rw [← a.mul,inv_mul_cancel,a.one]
  exact key ▸ hr

end Matching

/-- Every actual preconnected subset through an anchor lies in the
equality locus, regardless of other components of the two opens. -/
theorem actual_original_momentEqualLocus_preconnected
    (a : SmoothAction D G E M) (b : SmoothAction D G F N)
  (U : Opens M) (hU : ∀ (g : G) (x : U), a.action g x.val ∈ U)
  (f : U→N)
  (hf : ContMDiff IM IN ∞ f)
  (he : ∀ (g : G) (x : U), f (actualInvariantOpenOrbit a U hU x g) = b.action g (f x))
  (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
  (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ)
  (hμ : IsMomentMap a Ω μ) (hν : IsMomentMap b Ψ ν)
  (hForm : Form.pullback (E:=E) (F:=F) f Ψ.form =
    Form.pullback (E:=E) (F:=E) (Subtype.val : U→M) Ω.form) {s : Set U}
    (hs : IsPreconnected s) (x : s) (hx : ν (f x.val) = μ x.val.val) :
    s ⊆ actualNativeMomentEqualLocus U f μ ν :=
  hs.subset_isClopen (actual_original_momentEqualLocus_isClopen a b U hU f hf he Ω Ψ μ ν hμ hν hForm)
    ⟨x.val,x.property,hx⟩

#print axioms actual_original_momentComparisonDifference_locallyConstant
#print axioms actual_original_momentEqualLocus_isClopen
#print axioms actual_original_momentComparisonDifference_action
#print axioms actual_original_momentEqualLocus_invariant
#print axioms actual_original_momentEqualLocus_preconnected
end CannasHarness.Smooth.Ch30OriginalMomentComparison
