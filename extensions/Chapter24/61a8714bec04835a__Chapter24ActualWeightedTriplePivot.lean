import CannasHarness.Chapter24ActualWeightedPivotTransitions

/-! Cannas da Silva §24.5, printed p. 151. The literal weighted affine
lift on a three-pivot overlap composes by multiplication of the actual
roots; the resulting finite target multiplier is locally fixed for the
exact centered branches. No global orbifold atlas is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedTriplePivot

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions

variable {n : ℕ}

def actualWeightedTripleOverlap (i j k : Fin n) : Set (Transverse i) :=
  {v | (sliceVector i v).val j ≠ 0 ∧ (sliceVector i v).val k ≠ 0}

theorem actualWeightedTripleOverlap_open (i j k : Fin n) (hji : j ≠ i) (hki : k ≠ i) :
    IsOpen (actualWeightedTripleOverlap i j k) :=
  (actualWeightedCrossPivotOverlap_open i j hji).inter
    (actualWeightedCrossPivotOverlap_open i k hki)

private theorem actualWeightedNonzeroRoot {w : ℕ} (hw : 0 < w) {r z : ℂ}
    (hz : z ≠ 0) (hr : r^w = z) : r ≠ 0 := by
  intro h
  subst r
  rw [zero_pow hw.ne'] at hr
  exact hz hr.symm

/-- Reinstating the new pivot as 1 gives exactly the whole weighted
rescaled original vector, including at the omitted index. -/
theorem actualWeightedCrossPivot_fullVector (w : Fin n → ℕ) (i j : Fin n)
    (v : Transverse i) {r : ℂ} (hv : (sliceVector i v).val j ≠ 0)
    (hr : r ^ w j = (sliceVector i v).val j) (t : Fin n) :
    (sliceVector j (actualWeightedCrossPivotByRoot w i j r v)).val t =
      r⁻¹ ^ w t * (sliceVector i v).val t := by
  by_cases ht : t = j
  · subst t
    rw [sliceVector_pivot,inv_pow,hr,inv_mul_cancel₀ hv]
  · rw [sliceVector_transverse j _ t ht]
    rfl

theorem actualWeightedTriple_middle_nonzero (w : Fin n → ℕ) (i j k : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : v ∈ actualWeightedTripleOverlap i j k)
    {r : ℂ} (hr : r ^ w j = (sliceVector i v).val j) :
    (sliceVector j (actualWeightedCrossPivotByRoot w i j r v)).val k ≠ 0 := by
  have hn := actualWeightedNonzeroRoot hj hv.1 hr
  rw [actualWeightedCrossPivot_fullVector w i j v hv.1 hr k]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hn)) hv.2

/-- Multiplication of the two literal roots gives a root of the
old k-coordinate, and successive transverse lifts equal that exact lift. -/
theorem actualWeightedTriple_compose_root (w : Fin n → ℕ) (i j k : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : v ∈ actualWeightedTripleOverlap i j k)
    {r s : ℂ} (hr : r ^ w j = (sliceVector i v).val j)
    (hs : s ^ w k = (sliceVector j (actualWeightedCrossPivotByRoot w i j r v)).val k) :
    (r*s) ^ w k = (sliceVector i v).val k ∧
    actualWeightedCrossPivotByRoot w j k s (actualWeightedCrossPivotByRoot w i j r v) =
      actualWeightedCrossPivotByRoot w i k (r*s) v := by
  have hn := actualWeightedNonzeroRoot hj hv.1 hr
  constructor
  · rw [mul_pow,hs,actualWeightedCrossPivot_fullVector w i j v hv.1 hr k,
      ← mul_assoc,← mul_pow,mul_inv_cancel₀ hn,one_pow,one_mul]
  · funext t
    change s⁻¹ ^ w t.val * (sliceVector j (actualWeightedCrossPivotByRoot w i j r v)).val t.val =
      (r*s)⁻¹ ^ w t.val * (sliceVector i v).val t.val
    rw [actualWeightedCrossPivot_fullVector w i j v hv.1 hr t.val,mul_inv_rev,mul_pow,mul_assoc]

/-- Against any genuine direct target root, the composite differs by
the literal finite target rotation (r*s)⁻¹*t. -/
theorem actualWeightedTriple_compose_residual (w : Fin n → ℕ) (i j k : Fin n)
    (hj : 0 < w j) (hk : 0 < w k) (v : Transverse i)
    (hv : v ∈ actualWeightedTripleOverlap i j k) {r s t : ℂ}
    (hr : r ^ w j = (sliceVector i v).val j)
    (hs : s ^ w k = (sliceVector j (actualWeightedCrossPivotByRoot w i j r v)).val k)
    (ht : t ^ w k = (sliceVector i v).val k) :
    ∃ g : Residual w k, ((g.val : ℂˣ) : ℂ) = (r*s)⁻¹*t ∧
      residualScale w k g (actualWeightedCrossPivotByRoot w i k t v) =
        actualWeightedCrossPivotByRoot w j k s (actualWeightedCrossPivotByRoot w i j r v) := by
  obtain ⟨hpower,hcomp⟩ := actualWeightedTriple_compose_root w i j k hj v hv hr hs
  obtain ⟨g,hg,ha⟩ := actualWeightedCrossPivot_change_root w i k hk v hv.2 t (r*s) ht hpower
  exact ⟨g,hg,ha.trans hcomp.symm⟩

def actualWeightedTriple_first (w : Fin n → ℕ) (i j : Fin n)
    (v₀ v : Transverse i) : ℂ :=
  centeredRoot (w j) ((sliceVector i v₀).val j) ((sliceVector i v).val j)

def actualWeightedTriple_second (w : Fin n → ℕ) (i j k : Fin n)
    (v₀ v : Transverse i) : ℂ :=
  let P := fun u : Transverse i => actualWeightedCrossPivot w i j ((sliceVector i v₀).val j) u
  centeredRoot (w k) ((sliceVector j (P v₀)).val k) ((sliceVector j (P v)).val k)

def actualWeightedTriple_direct (w : Fin n → ℕ) (i k : Fin n)
    (v₀ v : Transverse i) : ℂ :=
  centeredRoot (w k) ((sliceVector i v₀).val k) ((sliceVector i v).val k)

def actualWeightedTriple_ratio (w : Fin n → ℕ) (i j k : Fin n)
    (v₀ v : Transverse i) : ℂ :=
  (actualWeightedTriple_first w i j v₀ v * actualWeightedTriple_second w i j k v₀ v)⁻¹ *
    actualWeightedTriple_direct w i k v₀ v

private theorem actualWeightedTriple_sliceCoord_continuous (i t : Fin n) :
    Continuous (fun v : Transverse i => (sliceVector i v).val t) :=
  (continuous_apply t).comp (continuous_subtype_val.comp (continuous_sliceVector i))

private theorem actualWeightedTriple_centered_middle_nonzero (w : Fin n → ℕ) (i j k : Fin n)
    (hj : 0 < w j) (v₀ : Transverse i) (h₀ : v₀ ∈ actualWeightedTripleOverlap i j k) :
    (sliceVector j (actualWeightedCrossPivot w i j ((sliceVector i v₀).val j) v₀)).val k ≠ 0 :=
  actualWeightedTriple_middle_nonzero w i j k hj v₀ h₀ (centeredRoot_pow (w j) hj h₀.1 h₀.1)

theorem actualWeightedTriple_centered_residual (w : Fin n → ℕ) (i j k : Fin n)
    (hj : 0 < w j) (hk : 0 < w k) (v₀ v : Transverse i)
    (h₀ : v₀ ∈ actualWeightedTripleOverlap i j k) (h : v ∈ actualWeightedTripleOverlap i j k) :
    ∃ g : Residual w k, ((g.val : ℂˣ) : ℂ) = actualWeightedTriple_ratio w i j k v₀ v ∧
      residualScale w k g (actualWeightedCrossPivotByRoot w i k (actualWeightedTriple_direct w i k v₀ v) v) =
        actualWeightedCrossPivotByRoot w j k (actualWeightedTriple_second w i j k v₀ v)
          (actualWeightedCrossPivotByRoot w i j (actualWeightedTriple_first w i j v₀ v) v) := by
  let r := actualWeightedTriple_first w i j v₀ v
  let s := actualWeightedTriple_second w i j k v₀ v
  let t := actualWeightedTriple_direct w i k v₀ v
  have hr : r ^ w j = (sliceVector i v).val j := centeredRoot_pow (w j) hj h₀.1 h.1
  have hB₀ := actualWeightedTriple_centered_middle_nonzero w i j k hj v₀ h₀
  have hB := actualWeightedTriple_middle_nonzero w i j k hj v h hr
  have hs : s ^ w k = (sliceVector j (actualWeightedCrossPivotByRoot w i j r v)).val k :=
    centeredRoot_pow (w k) hk hB₀ hB
  have ht : t ^ w k = (sliceVector i v).val k := centeredRoot_pow (w k) hk h₀.2 h.2
  exact actualWeightedTriple_compose_residual w i j k hj hk v h hr hs ht

theorem actualWeightedTriple_ratio_continuousAt (w : Fin n → ℕ) (i j k : Fin n)
    (hj : 0 < w j) (v₀ : Transverse i) (h₀ : v₀ ∈ actualWeightedTripleOverlap i j k) :
    ContinuousAt (actualWeightedTriple_ratio w i j k v₀) v₀ := by
  let P := fun v : Transverse i => actualWeightedCrossPivot w i j ((sliceVector i v₀).val j) v
  let r := actualWeightedTriple_first w i j v₀
  let s := actualWeightedTriple_second w i j k v₀
  let t := actualWeightedTriple_direct w i k v₀
  have hP : ContinuousAt P v₀ :=
    (actualWeightedCrossPivot_contDiffAt w i j hj v₀ h₀.1).continuousAt
  have hR : ContinuousAt r v₀ :=
    ContinuousAt.comp (f := fun v : Transverse i => (sliceVector i v).val j) (x := v₀)
      (centeredRoot_continuousAt (w j) h₀.1)
      (actualWeightedTriple_sliceCoord_continuous i j).continuousAt
  have hS : ContinuousAt s v₀ :=
    ContinuousAt.comp (f := (fun u : Transverse j => (sliceVector j u).val k) ∘ P) (x := v₀)
      (centeredRoot_continuousAt (w k)
        (actualWeightedTriple_centered_middle_nonzero w i j k hj v₀ h₀))
      ((actualWeightedTriple_sliceCoord_continuous j k).continuousAt.comp hP)
  have hT : ContinuousAt t v₀ :=
    ContinuousAt.comp (f := fun v : Transverse i => (sliceVector i v).val k) (x := v₀)
      (centeredRoot_continuousAt (w k) h₀.2)
      (actualWeightedTriple_sliceCoord_continuous i k).continuousAt
  have hRN : r v₀ ≠ 0 := Complex.exp_ne_zero _
  have hSN : s v₀ ≠ 0 := Complex.exp_ne_zero _
  exact ((hR.mul hS).inv₀ (mul_ne_zero hRN hSN)).mul hT

/-- The exact centered triple transition multiplier is locally constant,
proved in the true overlap by separation from the other finite roots. -/
theorem actualWeightedTriple_ratio_eventually_constant (w : Fin n → ℕ) (i j k : Fin n)
    (hji : j ≠ i) (hki : k ≠ i) (hj : 0 < w j) (hk : 0 < w k)
    (v₀ : Transverse i) (h₀ : v₀ ∈ actualWeightedTripleOverlap i j k) :
    ∀ᶠ v in 𝓝 v₀, actualWeightedTriple_ratio w i j k v₀ v = actualWeightedTriple_ratio w i j k v₀ v₀ := by
  let R := actualWeightedTriple_ratio w i j k v₀
  let S : Set ℂ := Set.range (fun g : Residual w k => ((g.val : ℂˣ) : ℂ))
  letI : Finite (Residual w k) := residual_finite w k hk
  have hF : S.Finite := Set.finite_range _
  have hOther : (S \ {R v₀}).Finite := hF.sdiff
  have hO : IsOpen (S \ {R v₀})ᶜ := hOther.isClosed.isOpen_compl
  have hAvoid : ∀ᶠ v in 𝓝 v₀, R v ∈ (S \ {R v₀})ᶜ :=
    (actualWeightedTriple_ratio_continuousAt w i j k hj v₀ h₀).preimage_mem_nhds
      (hO.mem_nhds (by
        change R v₀ ∉ S \ {R v₀}
        exact fun h => h.2 rfl))
  have hN : ∀ᶠ v in 𝓝 v₀, v ∈ actualWeightedTripleOverlap i j k :=
    (actualWeightedTripleOverlap_open i j k hji hki).mem_nhds h₀
  filter_upwards [hAvoid,hN] with v hAway hv
  obtain ⟨g,hg,_⟩ := actualWeightedTriple_centered_residual w i j k hj hk v₀ v h₀ hv
  have hR : R v ∈ S := ⟨g,hg⟩
  by_contra hne
  exact hAway ⟨hR,hne⟩

/-- A single actual target root of unity works on a neighborhood,
not a new point-dependent choice of a representative. -/
theorem actualWeightedTriple_centered_residual_eventually_fixed (w : Fin n → ℕ) (i j k : Fin n)
    (hji : j ≠ i) (hki : k ≠ i) (hj : 0 < w j) (hk : 0 < w k)
    (v₀ : Transverse i) (h₀ : v₀ ∈ actualWeightedTripleOverlap i j k) :
    ∃ g : Residual w k, ∀ᶠ v in 𝓝 v₀,
      v ∈ actualWeightedTripleOverlap i j k ∧
      ((g.val : ℂˣ) : ℂ) = actualWeightedTriple_ratio w i j k v₀ v ∧
      residualScale w k g (actualWeightedCrossPivotByRoot w i k (actualWeightedTriple_direct w i k v₀ v) v) =
        actualWeightedCrossPivotByRoot w j k (actualWeightedTriple_second w i j k v₀ v)
          (actualWeightedCrossPivotByRoot w i j (actualWeightedTriple_first w i j v₀ v) v) := by
  obtain ⟨g,hg,_⟩ := actualWeightedTriple_centered_residual w i j k hj hk v₀ v₀ h₀ h₀
  refine ⟨g,?_⟩
  have hO : ∀ᶠ v in 𝓝 v₀, v ∈ actualWeightedTripleOverlap i j k :=
    (actualWeightedTripleOverlap_open i j k hji hki).mem_nhds h₀
  filter_upwards [hO,actualWeightedTriple_ratio_eventually_constant w i j k hji hki hj hk v₀ h₀] with v hv he
  obtain ⟨h,hh,hs⟩ := actualWeightedTriple_centered_residual w i j k hj hk v₀ v h₀ hv
  have hG : h = g := Subtype.ext (Units.ext (hh.trans (he.trans hg.symm)))
  exact ⟨hv,hg.trans he.symm,hG ▸ hs⟩

#print axioms actualWeightedCrossPivot_fullVector
#print axioms actualWeightedTriple_compose_root
#print axioms actualWeightedTriple_compose_residual
#print axioms actualWeightedTriple_centered_residual
#print axioms actualWeightedTriple_ratio_eventually_constant
#print axioms actualWeightedTriple_centered_residual_eventually_fixed

end CannasHarness.Chapter24ActualWeightedTriplePivot
