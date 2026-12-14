import CannasHarness.Chapter24WeightedFiniteCoordinateChart
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Cannas da Silva §24.5, printed p.151. Actual different-pivot
local complex-smooth chart lifts for weighted projectivization.
The genuine existing centered root agrees near its own center with the
native local inverse of the complex power, without a global smooth root. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedPivotTransitions

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart

variable {n : ℕ}

/-- The very same earlier centered branch is complex C∞ at its nonzero
center, by the genuine inverse-function theorem for z ↦ z^k. -/
theorem actualWeightedCenteredRoot_contDiffAt (k : ℕ) (hk : 0 < k)
    {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℂ ∞ (centeredRoot k a) a := by
  let r := centeredRoot k a
  let x := r a
  let f : ℂ → ℂ := fun z => z ^ k
  let c : ℂ := (k : ℂ) * x ^ (k-1)
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  have hxa : f x = a := centeredRoot_pow k hk ha ha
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
  have hrC : ContinuousAt r a := centeredRoot_continuousAt k ha
  have hR : ∀ᶠ t in 𝓝 a, r t ∈ e.source :=
    hrC.preimage_mem_nhds (e.open_source.mem_nhds hSource)
  have hNZ : ∀ᶠ t : ℂ in 𝓝 a, t ≠ 0 :=
    isClosed_singleton.isOpen_compl.mem_nhds ha
  have heq : r =ᶠ[𝓝 a] e.symm := by
    filter_upwards [hR,hNZ] with t ht hnt
    have hp : e (r t) = t := centeredRoot_pow k hk ha hnt
    calc
      r t = e.symm (e (r t)) := (e.left_inv ht).symm
      _ = e.symm t := congrArg e.symm hp
  have hS : ContDiffAt ℂ ∞ (e.symm : ℂ → ℂ) a := by
    rw [← hxa]
    exact hC.to_localInverse hL hnz
  exact hS.congr_of_eventuallyEq heq

/-- Literal scalar rescaling in the source affine slice, then forgetting
the new pivot. The displayed root is that of the actual new pivot. -/
def actualWeightedCrossPivotByRoot (w : Fin n → ℕ) (i j : Fin n) (r : ℂ)
    (v : Transverse i) : Transverse j :=
  fun t => r⁻¹ ^ w t.val * (sliceVector i v).val t.val

def actualWeightedCrossPivot (w : Fin n → ℕ) (i j : Fin n) (a : ℂ)
    (v : Transverse i) : Transverse j :=
  actualWeightedCrossPivotByRoot w i j (centeredRoot (w j) a ((sliceVector i v).val j)) v

/-- The actual new-pivot nonvanishing overlap in the original affine
source chart, before taking its finite residual quotient. -/
theorem actualWeightedCrossPivotOverlap_open (i j : Fin n) (hji : j ≠ i) :
    IsOpen {v : Transverse i | (sliceVector i v).val j ≠ 0} := by
  have he : {v : Transverse i | (sliceVector i v).val j ≠ 0} =
      {v : Transverse i | v ⟨j,hji⟩ ≠ 0} := by
    ext v
    rw [mem_setOf_eq,mem_setOf_eq,sliceVector_transverse i v j hji]
  rw [he]
  exact isOpen_ne_fun (continuous_apply (⟨j,hji⟩ : {t : Fin n // t ≠ i})) continuous_const

private theorem actualWeightedSliceCoordinate_contDiff (i t : Fin n) :
    ContDiff ℂ ∞ (fun v : Transverse i => (sliceVector i v).val t) := by
  by_cases ht : t = i
  · subst t
    have he : (fun v : Transverse i => (sliceVector i v).val i) = fun _ => (1 : ℂ) :=
      funext (sliceVector_pivot i)
    rw [he]
    exact contDiff_const
  · have he : (fun v : Transverse i => (sliceVector i v).val t) = fun v => v ⟨t,ht⟩ :=
      funext fun v => sliceVector_transverse i v t ht
    rw [he]
    exact contDiff_apply ℂ ℂ (⟨t,ht⟩ : {j : Fin n // j ≠ i})

/-- A complex-smooth (hence ordinary smooth) germ of the literal
different-pivot transition above every actual overlap point. -/
theorem actualWeightedCrossPivot_contDiffAt (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) :
    ContDiffAt ℂ ∞ (actualWeightedCrossPivot w i j ((sliceVector i v).val j)) v := by
  let a := (sliceVector i v).val j
  let s : Transverse i → ℂ := fun u => (sliceVector i u).val j
  let r : Transverse i → ℂ := centeredRoot (w j) a ∘ s
  have hR : ContDiffAt ℂ ∞ r v :=
    (actualWeightedCenteredRoot_contDiffAt (w j) hj hv).comp v
      (actualWeightedSliceCoordinate_contDiff i j).contDiffAt
  have hN : r v ≠ 0 := Complex.exp_ne_zero _
  have hI : ContDiffAt ℂ ∞ (fun u => (r u)⁻¹) v := (contDiffAt_inv ℂ hN).comp v hR
  apply contDiffAt_pi.2
  intro t
  change ContDiffAt ℂ ∞ (fun u => (r u)⁻¹ ^ w t.val * (sliceVector i u).val t.val) v
  exact (hI.pow (w t.val)).mul (actualWeightedSliceCoordinate_contDiff i t.val).contDiffAt

/-- Arbitrary nonzero centers are allowed in the literal comparison:
on an actual overlap the normalized representative maps to the same
weighted projective point in both previously verified open charts. -/
theorem actualWeightedCrossPivot_quotient_eq (w : Fin n → ℕ) (i j : Fin n)
    (hi : 0 < w i) (hj : 0 < w j) {a : ℂ} (ha : a ≠ 0)
    (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) :
    (weightedCoordinateChart w j hj (residualMk w j (actualWeightedCrossPivot w i j a v))).val =
      (weightedCoordinateChart w i hi (residualMk w i v)).val := by
  let z : ChartDomain w j :=
    ⟨sliceVector i v,(mem_coordinatePatch_mk_iff w j (sliceVector i v)).2 hv⟩
  rw [weightedCoordinateChart_on_representative, weightedCoordinateChart_on_representative]
  exact congrArg Subtype.val (normalizedTransverse_on_orbit w j hj ha z)

/-- Any two roots of the actual nonzero target pivot give the same
target representative modulo its exact root-of-unity group. The
change of branch is the actual unit s⁻¹r, not an abstract relation. -/
theorem actualWeightedCrossPivot_change_root (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (r s : ℂ) (hr : r ^ w j = (sliceVector i v).val j)
    (hs : s ^ w j = (sliceVector i v).val j) :
    ∃ g : Residual w j, ((g.val : ℂˣ) : ℂ) = s⁻¹*r ∧
      residualScale w j g (actualWeightedCrossPivotByRoot w i j r v) =
        actualWeightedCrossPivotByRoot w i j s v := by
  have hnr : r ≠ 0 := by
    intro h
    subst r
    rw [zero_pow hj.ne'] at hr
    exact hv hr.symm
  have hns : s ≠ 0 := by
    intro h
    subst s
    rw [zero_pow hj.ne'] at hs
    exact hv hs.symm
  let u := Units.mk0 (s⁻¹*r) (mul_ne_zero (inv_ne_zero hns) hnr)
  have hu : u ∈ rootsOfUnity (w j) ℂ := by
    apply (mem_rootsOfUnity' (w j) u).2
    change (s⁻¹*r) ^ w j = 1
    rw [mul_pow,inv_pow,hr,hs,inv_mul_cancel₀ hv]
  refine ⟨⟨u,hu⟩,rfl,?_⟩
  funext t
  change (s⁻¹*r)^w t.val * (r⁻¹ ^ w t.val * (sliceVector i v).val t.val) =
    s⁻¹ ^ w t.val * (sliceVector i v).val t.val
  rw [← mul_assoc, ← mul_pow, mul_assoc, mul_inv_cancel₀ hnr, mul_one]

#print axioms actualWeightedCenteredRoot_contDiffAt
#print axioms actualWeightedCrossPivotOverlap_open
#print axioms actualWeightedCrossPivot_contDiffAt
#print axioms actualWeightedCrossPivot_quotient_eq
#print axioms actualWeightedCrossPivot_change_root

end CannasHarness.Chapter24ActualWeightedPivotTransitions
