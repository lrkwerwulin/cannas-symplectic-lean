import CannasHarness.Chapter24ActualWeightedPivotInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Cannas da Silva §24.5, printed pp. 150–151. The actual fixed
representative branches are smooth on a single open slit domain, not
merely smooth germs with a center which varies with the point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedPivotSlitSmooth

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedPivotInverse

variable {n : ℕ}

def actualWeightedRootSlit (a : ℂ) : Set ℂ :=
  {t | t / a ∈ Complex.slitPlane}

theorem actualWeightedRootSlit_open (a : ℂ) : IsOpen (actualWeightedRootSlit a) :=
  Complex.isOpen_slitPlane.preimage (continuous_id.div_const a)

theorem actualWeightedRootSlit_center {a : ℂ} (ha : a ≠ 0) :
    a ∈ actualWeightedRootSlit a := by
  change a / a ∈ Complex.slitPlane
  rw [div_self ha]
  exact Complex.one_mem_slitPlane

private theorem actualWeightedRootSlit_ne_zero {a t : ℂ} (ht : t ∈ actualWeightedRootSlit a) :
    t ≠ 0 := by
  change t / a ∈ Complex.slitPlane at ht
  intro hz
  apply Complex.slitPlane_ne_zero ht
  simp [hz]

/-- The exact fixed-center root equals a genuine local power inverse at
every point of its rotated slit, without using the derivative of log. -/
theorem actualWeightedCenteredRoot_contDiffAt_slit (k : ℕ) (hk : 0 < k)
    {a t : ℂ} (ha : a ≠ 0) (ht : t ∈ actualWeightedRootSlit a) :
    ContDiffAt ℂ ∞ (centeredRoot k a) t := by
  let r := centeredRoot k a
  let x := r t
  let f : ℂ → ℂ := fun z => z ^ k
  let c : ℂ := (k : ℂ) * x ^ (k-1)
  have htn : t ≠ 0 := actualWeightedRootSlit_ne_zero ht
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  have hxt : f x = t := centeredRoot_pow k hk ha htn
  have hc : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ hx)
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have hL : HasFDerivAt f (L : ℂ →L[ℂ] ℂ) x := by
    have hlin : (L : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ c := by
      apply ContinuousLinearMap.ext
      intro z
      change c*z = z*c
      exact mul_comm _ _
    rw [hlin]
    exact (hasDerivAt_pow k x).hasFDerivAt
  have hC : ContDiffAt ℂ ∞ f x := (contDiff_id.pow k).contDiffAt
  have hnz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph f hL hnz
  have hSource : x ∈ e.source := hC.mem_toOpenPartialHomeomorph_source hL hnz
  have hlog : ContinuousAt (fun y : ℂ => Complex.log (y / a)) t :=
    (continuous_id.div_const a).continuousAt.clog ht
  have hrC : ContinuousAt r t :=
    (continuousAt_const.add hlog |>.div_const (k : ℂ)).cexp
  have hR : ∀ᶠ z in 𝓝 t, r z ∈ e.source :=
    hrC.preimage_mem_nhds (e.open_source.mem_nhds hSource)
  have hNZ : ∀ᶠ z : ℂ in 𝓝 t, z ≠ 0 :=
    isClosed_singleton.isOpen_compl.mem_nhds htn
  have heq : r =ᶠ[𝓝 t] e.symm := by
    filter_upwards [hR,hNZ] with z hz hzn
    have hp : e (r z) = z := centeredRoot_pow k hk ha hzn
    exact (e.left_inv hz).symm.trans (congrArg e.symm hp)
  have hS : ContDiffAt ℂ ∞ (e.symm : ℂ → ℂ) t := by
    rw [← hxt]
    exact hC.to_localInverse hL hnz
  exact hS.congr_of_eventuallyEq heq

theorem actualWeightedCenteredRoot_contDiffOn_slit (k : ℕ) (hk : 0 < k)
    {a : ℂ} (ha : a ≠ 0) :
    ContDiffOn ℂ ∞ (centeredRoot k a) (actualWeightedRootSlit a) := by
  intro t ht
  exact (actualWeightedCenteredRoot_contDiffAt_slit k hk ha ht).contDiffWithinAt

def actualWeightedPivotSlit (i j : Fin n) (a : ℂ) : Set (Transverse i) :=
  (fun v => (sliceVector i v).val j) ⁻¹' actualWeightedRootSlit a

private theorem actualWeightedSlitSliceCoord_contDiff (i j : Fin n) :
    ContDiff ℂ ∞ (fun v : Transverse i => (sliceVector i v).val j) := by
  by_cases h : j = i
  · subst j
    rw [show (fun v : Transverse i => (sliceVector i v).val i) = fun _ => (1 : ℂ) from
      funext (sliceVector_pivot i)]
    exact contDiff_const
  · rw [show (fun v : Transverse i => (sliceVector i v).val j) = fun v => v ⟨j,h⟩ from
      funext fun v => sliceVector_transverse i v j h]
    exact contDiff_apply ℂ ℂ (⟨j,h⟩ : {t : Fin n // t ≠ i})

theorem actualWeightedPivotSlit_open (i j : Fin n) (a : ℂ) :
    IsOpen (actualWeightedPivotSlit i j a) :=
  (actualWeightedRootSlit_open a).preimage (actualWeightedSlitSliceCoord_contDiff i j).continuous

/-- A constant prefactor includes the exact reverse root phase; there
is no recentering of either formula while varying the vector. -/
private theorem actualWeightedCrossPivotBySlitPhase_contDiffOn (w : Fin n → ℕ)
    (i j : Fin n) (hj : 0 < w j) {a : ℂ} (ha : a ≠ 0) (b : ℂ) (hb : b ≠ 0) :
    ContDiffOn ℂ ∞
      (fun v : Transverse i =>
        actualWeightedCrossPivotByRoot w i j (b * centeredRoot (w j) a ((sliceVector i v).val j)) v)
      (actualWeightedPivotSlit i j a) := by
  intro v hv
  let p := fun x : Transverse i => (sliceVector i x).val j
  let R := centeredRoot (w j) a
  let r := fun x : Transverse i => b * (R ∘ p) x
  have hRp : ContDiffAt ℂ ∞ R (p v) := actualWeightedCenteredRoot_contDiffAt_slit (w j) hj ha hv
  have hp : ContDiffAt ℂ ∞ p v := (actualWeightedSlitSliceCoord_contDiff i j).contDiffAt
  have hComp : ContDiffAt ℂ ∞ (R ∘ p) v := hRp.comp v hp
  have hR : ContDiffAt ℂ ∞ r v := contDiffAt_const.mul hComp
  have hN : r v ≠ 0 := mul_ne_zero hb (Complex.exp_ne_zero _)
  have hI : ContDiffAt ℂ ∞ (fun x => (r x)⁻¹) v := (contDiffAt_inv ℂ hN).comp v hR
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.2
  intro t
  change ContDiffAt ℂ ∞ (fun x => (r x)⁻¹ ^ w t.val * (sliceVector i x).val t.val) v
  exact (hI.pow (w t.val)).mul (actualWeightedSlitSliceCoord_contDiff i t.val).contDiffAt

theorem actualWeightedPivotForward_contDiffOn_slit (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) :
    ContDiffOn ℂ ∞ (actualWeightedPivotForward w i j v)
      (actualWeightedPivotSlit i j ((sliceVector i v).val j)) := by
  change ContDiffOn ℂ ∞
    (fun x : Transverse i =>
      actualWeightedCrossPivotByRoot w i j (centeredRoot (w j) ((sliceVector i v).val j)
        ((sliceVector i x).val j)) x)
    (actualWeightedPivotSlit i j ((sliceVector i v).val j))
  simpa only [one_mul] using actualWeightedCrossPivotBySlitPhase_contDiffOn w i j hj hv 1 one_ne_zero

theorem actualWeightedPivotReverse_contDiffOn_slit (w : Fin n → ℕ) (i j : Fin n)
    (hi : 0 < w i) (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) :
    ContDiffOn ℂ ∞ (actualWeightedPivotReverse w i j v)
      (actualWeightedPivotSlit j i (actualWeightedPivotReverseCenter w i j v)) := by
  let b := actualWeightedPivotReversePhase w i j v
  have hb : b ≠ 0 := inv_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  exact actualWeightedCrossPivotBySlitPhase_contDiffOn w j i hi
    (actualWeightedPivotReverseCenter_ne_zero w i j hj v hv) b hb

#print axioms actualWeightedRootSlit_open
#print axioms actualWeightedRootSlit_center
#print axioms actualWeightedCenteredRoot_contDiffAt_slit
#print axioms actualWeightedCenteredRoot_contDiffOn_slit
#print axioms actualWeightedPivotSlit_open
#print axioms actualWeightedPivotForward_contDiffOn_slit
#print axioms actualWeightedPivotReverse_contDiffOn_slit

end CannasHarness.Chapter24ActualWeightedPivotSlitSmooth
