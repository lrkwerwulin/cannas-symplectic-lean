import CannasHarness.Chapter24ActualWeightedTriplePivot

/-! Cannas da Silva §24.5, printed p. 151: literal reverse branch
for the actual weighted different-pivot lift, with finite phase chosen
to invert the specified original affine point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedPivotInverse

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedTriplePivot

variable {n : ℕ}

def actualWeightedPivotForwardRoot (w : Fin n → ℕ) (i j : Fin n)
    (v₀ v : Transverse i) : ℂ :=
  centeredRoot (w j) ((sliceVector i v₀).val j) ((sliceVector i v).val j)

def actualWeightedPivotForward (w : Fin n → ℕ) (i j : Fin n)
    (v₀ v : Transverse i) : Transverse j :=
  actualWeightedCrossPivotByRoot w i j (actualWeightedPivotForwardRoot w i j v₀ v) v

def actualWeightedPivotReverseCenter (w : Fin n → ℕ) (i j : Fin n)
    (v₀ : Transverse i) : ℂ :=
  (sliceVector j (actualWeightedPivotForward w i j v₀ v₀)).val i

def actualWeightedPivotReversePhase (w : Fin n → ℕ) (i j : Fin n)
    (v₀ : Transverse i) : ℂ :=
  let b := actualWeightedPivotReverseCenter w i j v₀
  (actualWeightedPivotForwardRoot w i j v₀ v₀ * centeredRoot (w i) b b)⁻¹

def actualWeightedPivotReverseRoot (w : Fin n → ℕ) (i j : Fin n)
    (v₀ : Transverse i) (u : Transverse j) : ℂ :=
  actualWeightedPivotReversePhase w i j v₀ *
    centeredRoot (w i) (actualWeightedPivotReverseCenter w i j v₀) ((sliceVector j u).val i)

def actualWeightedPivotReverse (w : Fin n → ℕ) (i j : Fin n)
    (v₀ : Transverse i) (u : Transverse j) : Transverse i :=
  actualWeightedCrossPivotByRoot w j i (actualWeightedPivotReverseRoot w i j v₀ u) u

private theorem actualWeightedPivot_inverse_one (w : Fin n → ℕ) (i : Fin n) (v : Transverse i) :
    actualWeightedCrossPivotByRoot w i i 1 v = v := by
  funext t
  change (1 : ℂ)⁻¹ ^ w t.val * (sliceVector i v).val t.val = v t
  rw [inv_one,one_pow,one_mul,sliceVector_transverse i v t.val t.property]

theorem actualWeightedPivotReverseCenter_eq (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v₀ : Transverse i) (h₀ : (sliceVector i v₀).val j ≠ 0) :
    actualWeightedPivotReverseCenter w i j v₀ =
      (actualWeightedPivotForwardRoot w i j v₀ v₀)⁻¹ ^ w i := by
  let r := actualWeightedPivotForwardRoot w i j v₀ v₀
  have hr : r ^ w j = (sliceVector i v₀).val j := centeredRoot_pow (w j) hj h₀ h₀
  change (sliceVector j (actualWeightedCrossPivotByRoot w i j r v₀)).val i = r⁻¹ ^ w i
  rw [actualWeightedCrossPivot_fullVector w i j v₀ h₀ hr i,sliceVector_pivot,mul_one]

theorem actualWeightedPivotReverseCenter_ne_zero (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v₀ : Transverse i) (h₀ : (sliceVector i v₀).val j ≠ 0) :
    actualWeightedPivotReverseCenter w i j v₀ ≠ 0 := by
  rw [actualWeightedPivotReverseCenter_eq w i j hj v₀ h₀]
  exact pow_ne_zero _ (inv_ne_zero (Complex.exp_ne_zero _))

/-- The needed correction itself belongs to the literal finite i-pivot group. -/
theorem actualWeightedPivotReversePhase_power (w : Fin n → ℕ) (i j : Fin n)
    (hi : 0 < w i) (hj : 0 < w j) (v₀ : Transverse i)
    (h₀ : (sliceVector i v₀).val j ≠ 0) :
    actualWeightedPivotReversePhase w i j v₀ ^ w i = 1 := by
  let r := actualWeightedPivotForwardRoot w i j v₀ v₀
  let b := actualWeightedPivotReverseCenter w i j v₀
  let s := centeredRoot (w i) b b
  have hn : r ≠ 0 := Complex.exp_ne_zero _
  have hb : b ≠ 0 := actualWeightedPivotReverseCenter_ne_zero w i j hj v₀ h₀
  have hp : s ^ w i = b := centeredRoot_pow (w i) hi hb hb
  have hb' : b = r⁻¹ ^ w i := actualWeightedPivotReverseCenter_eq w i j hj v₀ h₀
  have hh : (r*s)^w i = 1 := by
    rw [mul_pow,hp,hb',← mul_pow,mul_inv_cancel₀ hn,one_pow]
  change ((r*s)⁻¹)^w i = 1
  rw [inv_pow,hh,inv_one]

theorem actualWeightedPivotReverseRoot_power (w : Fin n → ℕ) (i j : Fin n)
    (hi : 0 < w i) (hj : 0 < w j) (v₀ : Transverse i)
    (h₀ : (sliceVector i v₀).val j ≠ 0) (u : Transverse j)
    (hu : (sliceVector j u).val i ≠ 0) :
    actualWeightedPivotReverseRoot w i j v₀ u ^ w i = (sliceVector j u).val i := by
  let b := actualWeightedPivotReverseCenter w i j v₀
  have hb : b ≠ 0 := actualWeightedPivotReverseCenter_ne_zero w i j hj v₀ h₀
  change (actualWeightedPivotReversePhase w i j v₀ *
    centeredRoot (w i) b ((sliceVector j u).val i))^w i = (sliceVector j u).val i
  rw [mul_pow,actualWeightedPivotReversePhase_power w i j hi hj v₀ h₀,
    centeredRoot_pow (w i) hi hb hu,one_mul]

theorem actualWeightedPivotReverseRoot_base (w : Fin n → ℕ) (i j : Fin n)
    (v₀ : Transverse i) :
    actualWeightedPivotReverseRoot w i j v₀ (actualWeightedPivotForward w i j v₀ v₀) =
      (actualWeightedPivotForwardRoot w i j v₀ v₀)⁻¹ := by
  let r := actualWeightedPivotForwardRoot w i j v₀ v₀
  let b := actualWeightedPivotReverseCenter w i j v₀
  let s := centeredRoot (w i) b b
  have hs : s ≠ 0 := Complex.exp_ne_zero _
  change (r*s)⁻¹*s = r⁻¹
  rw [mul_inv_rev,mul_comm s⁻¹ r⁻¹,mul_assoc,inv_mul_cancel₀ hs,mul_one]

theorem actualWeightedPivotReverse_base (w : Fin n → ℕ) (i j : Fin n)
    (hi : 0 < w i) (hj : 0 < w j) (v₀ : Transverse i)
    (h₀ : (sliceVector i v₀).val j ≠ 0) :
    actualWeightedPivotReverse w i j v₀ (actualWeightedPivotForward w i j v₀ v₀) = v₀ := by
  let r := actualWeightedPivotForwardRoot w i j v₀ v₀
  let u := actualWeightedPivotForward w i j v₀ v₀
  let s := actualWeightedPivotReverseRoot w i j v₀ u
  have hr : r ^ w j = (sliceVector i v₀).val j := centeredRoot_pow (w j) hj h₀ h₀
  have hb : (sliceVector j u).val i ≠ 0 := actualWeightedPivotReverseCenter_ne_zero w i j hj v₀ h₀
  have hs : s ^ w i = (sliceVector j u).val i := actualWeightedPivotReverseRoot_power w i j hi hj v₀ h₀ u hb
  have hc := (actualWeightedTriple_compose_root w i j i hj v₀ ⟨h₀,by simp⟩ hr hs).2
  have hprod : r*s = 1 := by
    have he : s = r⁻¹ := actualWeightedPivotReverseRoot_base w i j v₀
    have hn : r ≠ 0 := Complex.exp_ne_zero _
    rw [he,mul_inv_cancel₀ hn]
  change actualWeightedCrossPivotByRoot w j i s (actualWeightedCrossPivotByRoot w i j r v₀) = v₀
  rw [hc,hprod,actualWeightedPivot_inverse_one]

private theorem actualWeightedPivot_sliceCoordinate_continuous (i t : Fin n) :
    Continuous (fun v : Transverse i => (sliceVector i v).val t) :=
  (continuous_apply t).comp (continuous_subtype_val.comp (continuous_sliceVector i))

theorem actualWeightedPivotForward_contDiffAt (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v₀ : Transverse i) (h₀ : (sliceVector i v₀).val j ≠ 0) :
    ContDiffAt ℂ ∞ (actualWeightedPivotForward w i j v₀) v₀ :=
  actualWeightedCrossPivot_contDiffAt w i j hj v₀ h₀

theorem actualWeightedPivotReverse_contDiffAt (w : Fin n → ℕ) (i j : Fin n)
    (hi : 0 < w i) (hj : 0 < w j) (v₀ : Transverse i)
    (h₀ : (sliceVector i v₀).val j ≠ 0) :
    ContDiffAt ℂ ∞ (actualWeightedPivotReverse w i j v₀) (actualWeightedPivotForward w i j v₀ v₀) := by
  let u₀ := actualWeightedPivotForward w i j v₀ v₀
  let b := actualWeightedPivotReverseCenter w i j v₀
  let c := actualWeightedPivotReversePhase w i j v₀
  let P := actualWeightedCrossPivot w j i b
  let scale : Transverse i → Transverse i := fun u t => c⁻¹ ^ w t.val * u t
  have hb : (sliceVector j u₀).val i ≠ 0 := actualWeightedPivotReverseCenter_ne_zero w i j hj v₀ h₀
  have hP : ContDiffAt ℂ ∞ P u₀ := actualWeightedCrossPivot_contDiffAt w j i hi u₀ hb
  have hScale : ContDiff ℂ ∞ scale := by
    apply contDiff_pi.2
    intro t
    exact contDiff_const.mul (contDiff_apply ℂ ℂ t)
  have he : actualWeightedPivotReverse w i j v₀ = scale ∘ P := by
    funext u t
    change (c * centeredRoot (w i) b ((sliceVector j u).val i))⁻¹ ^ w t.val *
        (sliceVector j u).val t.val =
      c⁻¹ ^ w t.val * ((centeredRoot (w i) b ((sliceVector j u).val i))⁻¹ ^ w t.val *
        (sliceVector j u).val t.val)
    rw [mul_inv_rev,mul_pow]
    ac_rfl
  rw [he]
  exact hScale.contDiffAt.comp u₀ hP

private theorem actualWeightedPivotForwardRoot_continuousAt (w : Fin n → ℕ) (i j : Fin n)
    (v₀ : Transverse i) (h₀ : (sliceVector i v₀).val j ≠ 0) :
    ContinuousAt (actualWeightedPivotForwardRoot w i j v₀) v₀ :=
  ContinuousAt.comp (f := fun v : Transverse i => (sliceVector i v).val j) (x := v₀)
    (centeredRoot_continuousAt (w j) h₀) (actualWeightedPivot_sliceCoordinate_continuous i j).continuousAt

private theorem actualWeightedPivotReverseRoot_continuousAt (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v₀ : Transverse i) (h₀ : (sliceVector i v₀).val j ≠ 0) :
    ContinuousAt (actualWeightedPivotReverseRoot w i j v₀) (actualWeightedPivotForward w i j v₀ v₀) := by
  let u₀ := actualWeightedPivotForward w i j v₀ v₀
  have hB := actualWeightedPivotReverseCenter_ne_zero w i j hj v₀ h₀
  exact continuousAt_const.mul (ContinuousAt.comp
    (f := fun u : Transverse j => (sliceVector j u).val i) (x := u₀)
    (centeredRoot_continuousAt (w i) hB) (actualWeightedPivot_sliceCoordinate_continuous j i).continuousAt)

private theorem eventually_eq_one_of_true_finite_power {X : Type*} [TopologicalSpace X]
    {x : X} (w : ℕ) (hw : 0 < w) (f : X → ℂ)
    (hc : ContinuousAt f x) (hx : f x = 1) (hp : ∀ᶠ y in 𝓝 x, f y ^ w = 1) :
    ∀ᶠ y in 𝓝 x, f y = 1 := by
  let S : Set ℂ := Set.range (fun g : rootsOfUnity w ℂ => ((g.val : ℂˣ) : ℂ))
  letI : NeZero w := ⟨hw.ne'⟩
  letI : Finite (rootsOfUnity w ℂ) := inferInstance
  have hS : S.Finite := Set.finite_range _
  have hOther : (S \ {1}).Finite := hS.sdiff
  have hO : IsOpen (S \ {1})ᶜ := hOther.isClosed.isOpen_compl
  have hA := hc.preimage_mem_nhds (hO.mem_nhds (by
    rw [hx]
    exact fun h => h.2 rfl))
  filter_upwards [hp,hA] with y hy hAway
  have hn : f y ≠ 0 := by
    intro hz
    rw [hz,zero_pow hw.ne'] at hy
    exact zero_ne_one hy
  let g := Units.mk0 (f y) hn
  have hg : g ∈ rootsOfUnity w ℂ := (mem_rootsOfUnity' w g).2 hy
  have hMem : f y ∈ S := ⟨⟨g,hg⟩,rfl⟩
  by_contra hne
  exact hAway ⟨hMem,hne⟩

private theorem actualWeightedPivot_aux_eventual_inverse (w : Fin n → ℕ) (i j : Fin n)
    (hji : j ≠ i) (hi : 0 < w i) (hj : 0 < w j) (v₀ : Transverse i)
    (h₀ : (sliceVector i v₀).val j ≠ 0) (r : Transverse i → ℂ) (s : Transverse j → ℂ)
    (hr : ∀ v : Transverse i, (sliceVector i v).val j ≠ 0 → r v ^ w j = (sliceVector i v).val j)
    (hs : ∀ u : Transverse j, (sliceVector j u).val i ≠ 0 → s u ^ w i = (sliceVector j u).val i)
    (hR : ContinuousAt r v₀) :
    let F := fun v : Transverse i => actualWeightedCrossPivotByRoot w i j (r v) v
    let G := fun u : Transverse j => actualWeightedCrossPivotByRoot w j i (s u) u
    ContinuousAt F v₀ → ContinuousAt s (F v₀) → r v₀*s (F v₀) = 1 →
      ∀ᶠ v in 𝓝 v₀, G (F v) = v := by
  let F := fun v : Transverse i => actualWeightedCrossPivotByRoot w i j (r v) v
  let G := fun u : Transverse j => actualWeightedCrossPivotByRoot w j i (s u) u
  change ContinuousAt F v₀ → ContinuousAt s (F v₀) → r v₀*s (F v₀) = 1 →
    ∀ᶠ v in 𝓝 v₀, G (F v) = v
  intro hF hS hProd
  let p : Transverse i → ℂ := fun v => r v*s (F v)
  have hP : ContinuousAt p v₀ :=
    hR.mul (ContinuousAt.comp (f := F) (x := v₀) hS hF)
  have hO : ∀ᶠ v : Transverse i in 𝓝 v₀, (sliceVector i v).val j ≠ 0 :=
    (actualWeightedCrossPivotOverlap_open i j hji).mem_nhds h₀
  have hData (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) :
      p v ^ w i = 1 ∧ G (F v) = actualWeightedCrossPivotByRoot w i i (p v) v := by
    have ht : v ∈ actualWeightedTripleOverlap i j i := ⟨hv,by simp⟩
    have hk : (sliceVector j (F v)).val i ≠ 0 :=
      actualWeightedTriple_middle_nonzero w i j i hj v ht (hr v hv)
    have hd := actualWeightedTriple_compose_root w i j i hj v ht (hr v hv) (hs (F v) hk)
    exact ⟨hd.1.trans (sliceVector_pivot i v),hd.2⟩
  have hp : ∀ᶠ v in 𝓝 v₀, p v ^ w i = 1 := hO.mono fun v hv => (hData v hv).1
  have hOne := eventually_eq_one_of_true_finite_power (w i) hi p hP hProd hp
  filter_upwards [hO,hOne] with v hv he
  rw [(hData v hv).2,he,actualWeightedPivot_inverse_one]

/-- The true phase-corrected reverse and the earlier literal forward
map are mutually inverse in actual neighborhoods of the selected points. -/
theorem actualWeightedPivot_local_inverse (w : Fin n → ℕ) (i j : Fin n)
    (hji : j ≠ i) (hi : 0 < w i) (hj : 0 < w j) (v₀ : Transverse i)
    (h₀ : (sliceVector i v₀).val j ≠ 0) :
    let F := actualWeightedPivotForward w i j v₀
    let G := actualWeightedPivotReverse w i j v₀
    (∀ᶠ v in 𝓝 v₀, G (F v) = v) ∧ (∀ᶠ u in 𝓝 (F v₀), F (G u) = u) := by
  let F := actualWeightedPivotForward w i j v₀
  let G := actualWeightedPivotReverse w i j v₀
  let r := actualWeightedPivotForwardRoot w i j v₀
  let s := actualWeightedPivotReverseRoot w i j v₀
  let u₀ := F v₀
  have hr (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) :
      r v ^ w j = (sliceVector i v).val j := centeredRoot_pow (w j) hj h₀ hv
  have hs (u : Transverse j) (hu : (sliceVector j u).val i ≠ 0) :
      s u ^ w i = (sliceVector j u).val i := actualWeightedPivotReverseRoot_power w i j hi hj v₀ h₀ u hu
  have hB : (sliceVector j u₀).val i ≠ 0 := actualWeightedPivotReverseCenter_ne_zero w i j hj v₀ h₀
  have hR : ContinuousAt r v₀ := actualWeightedPivotForwardRoot_continuousAt w i j v₀ h₀
  have hS : ContinuousAt s u₀ := actualWeightedPivotReverseRoot_continuousAt w i j hj v₀ h₀
  have hF : ContinuousAt F v₀ := (actualWeightedPivotForward_contDiffAt w i j hj v₀ h₀).continuousAt
  have hG : ContinuousAt G u₀ := (actualWeightedPivotReverse_contDiffAt w i j hi hj v₀ h₀).continuousAt
  have hBase : G u₀ = v₀ := actualWeightedPivotReverse_base w i j hi hj v₀ h₀
  have hRoot : s u₀ = (r v₀)⁻¹ := actualWeightedPivotReverseRoot_base w i j v₀
  have hN : r v₀ ≠ 0 := Complex.exp_ne_zero _
  have hLeft : r v₀*s u₀ = 1 := by rw [hRoot,mul_inv_cancel₀ hN]
  have hRight : s u₀*r (G u₀) = 1 := by rw [hBase,hRoot,inv_mul_cancel₀ hN]
  have hR' : ContinuousAt r (G u₀) := by rwa [hBase]
  exact ⟨actualWeightedPivot_aux_eventual_inverse w i j hji hi hj v₀ h₀ r s hr hs hR hF hS hLeft,
    actualWeightedPivot_aux_eventual_inverse w j i hji.symm hj hi u₀ hB s r hs hr hS hG hR' hRight⟩

#print axioms actualWeightedPivotReversePhase_power
#print axioms actualWeightedPivotReverse_base
#print axioms actualWeightedPivotReverse_contDiffAt
#print axioms actualWeightedPivot_local_inverse

end CannasHarness.Chapter24ActualWeightedPivotInverse
