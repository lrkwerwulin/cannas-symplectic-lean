import CannasHarness.Chapter05NativeRadialArcStraightening

/-! Transport the literal supported rectangular cut isotopies through
the actual ordered ambient charts. The first map extends the terminal
subarc; the reverse and inverse of the same explicit construction
shortens the initial subarc. Both time-dependent inverses are honest. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05AxisChartSupportedArcSurgery
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05SupportedAxisCutIsotopy
  Ch05NativeRadialArcStraightening Ch05SimplePathCutAndJoin

structure ArcCutAmbientIsotopy (U : Set Plane) where
  support : Set Plane
  family : I → Plane ≃ₜ Plane
  support_compact : IsCompact support
  support_in : support ⊆ U
  forward_continuous : Continuous (fun v : I × Plane => family v.1 v.2)
  inverse_continuous : Continuous (fun v : I × Plane => (family v.1).symm v.2)
  at_zero : ∀ x, family 0 x = x
  fixed_off_support : ∀ t x, x ∉ support → family t x = x

def ArcCutAmbientIsotopy.invert {U : Set Plane} (B : ArcCutAmbientIsotopy U) : ArcCutAmbientIsotopy U where
  support := B.support
  family t := (B.family t).symm
  support_compact := B.support_compact
  support_in := B.support_in
  forward_continuous := B.inverse_continuous
  inverse_continuous := B.forward_continuous
  at_zero x := (B.family 0).symm_apply_eq.mpr (B.at_zero x).symm
  fixed_off_support t x hx := (B.family t).symm_apply_eq.mpr (B.fixed_off_support t x hx).symm

theorem ArcCutAmbientIsotopy.fixed_off_open {U : Set Plane} (B : ArcCutAmbientIsotopy U)
    (t : I) (x : Plane) (hx : x ∉ U) : B.family t x = x :=
  B.fixed_off_support t x (fun h => hx (B.support_in h))

private def reflectAxis : Plane ≃ₜ Plane where
  toFun p := (-p.1,p.2)
  invFun p := (-p.1,p.2)
  left_inv p := Prod.ext (neg_neg p.1) rfl
  right_inv p := Prod.ext (neg_neg p.1) rfl
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

private def reverseOrderedAxisChart {a b : Plane} {P : Path a b} (A : OrderedAxisChart P) :
    OrderedAxisChart P.symm where
  coords := A.coords.trans reflectAxis
  on_axis t := A.on_axis (unitInterval.symm t)
  strictly_increasing := by
    intro s t h
    change -(A.coords (P (unitInterval.symm s))).1 < -(A.coords (P (unitInterval.symm t))).1
    have h' : unitInterval.symm t < unitInterval.symm s := by
      change 1 - (t : ℝ) < 1 - (s : ℝ)
      exact sub_lt_sub_left (show (s : ℝ) < (t : ℝ) from h) 1
    exact neg_lt_neg (A.strictly_increasing h')

/-- The image of the terminal interval is literal, even at its cut
endpoint. The supporting open set need contain only the initial
short prefix and not the rest of the arc. -/
theorem actual_ordered_arc_uncrop_in_prefix_open {a b : Plane} {P : Path a b}
    (A : OrderedAxisChart P) {s : I} (hs : s < 1)
    {U : Set Plane} (ho : IsOpen U) (hU : P '' Icc 0 s ⊆ U) :
    ∃ B : ArcCutAmbientIsotopy U,
      B.family 1 (P s) = a ∧ B.family 1 '' (P '' Icc s 1) = range P := by
  let E := A.coords
  let V : Set Plane := E '' U
  let ax := (E a).1
  let cx := (E (P s)).1
  let bx := (E b).1
  have hx₁ : ax ≤ cx := by
    change (E a).1 ≤ (E (P s)).1
    simpa only [P.source] using A.strictly_increasing.monotone (show (0 : I) ≤ s from s.2.1)
  have hx₂ : cx < bx := by
    change (E (P s)).1 < (E b).1
    simpa only [P.target] using A.strictly_increasing hs
  have hV : horizontalArc ax cx ⊆ V := by
    change horizontalArc (E a).1 (E (P s)).1 ⊆ V
    rw [← ordered_axis_chart_maps_prefix A s]
    exact image_mono hU
  obtain ⟨K,H,hK,hKV,hH,hHi,h₀,hOff,hcut,hImage⟩ :=
    actual_supported_horizontal_extension hx₁ hx₂ (E.isOpenMap U ho) hV
  let Bfam : I → Plane ≃ₜ Plane := fun t => (E.trans (H t)).trans E.symm
  have hB : Continuous (fun q : I × Plane => Bfam q.1 q.2) :=
    E.symm.continuous.comp (hH.comp (continuous_fst.prodMk (E.continuous.comp continuous_snd)))
  have hBi : Continuous (fun q : I × Plane => (Bfam q.1).symm q.2) :=
    E.symm.continuous.comp (hHi.comp (continuous_fst.prodMk (E.continuous.comp continuous_snd)))
  have hS : E.symm '' K ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨x,hx,he⟩ := hKV hq
    rw [← he,E.symm_apply_apply]
    exact hx
  have hI (t : I) (x : Plane) (hx : x ∉ E.symm '' K) : Bfam t x = x := by
    have hN : E x ∉ K := fun he => hx ⟨E x,he,E.symm_apply_apply x⟩
    change E.symm (H t (E x)) = x
    rw [hOff t _ hN,E.symm_apply_apply]
  have hB0 (x : Plane) : Bfam 0 x = x := by
    change E.symm (H 0 (E x)) = x
    rw [h₀,E.symm_apply_apply]
  let B : ArcCutAmbientIsotopy U :=
    ⟨E.symm '' K,Bfam,hK.image E.symm.continuous,hS,hB,hBi,hB0,hI⟩
  refine ⟨B,?_ ,?_⟩
  · apply E.injective
    change E (E.symm (H 1 (E (P s)))) = E a
    rw [E.apply_symm_apply]
    have he : E (P s) = horizontalAxis cx := Prod.ext rfl (A.on_axis s)
    have he' : E a = horizontalAxis ax := by
      have hn : (E a).2 = 0 := by rw [← P.source]; exact A.on_axis 0
      exact Prod.ext rfl hn
    rw [he,he',hcut]
  · change Bfam 1 '' (P '' Icc s 1) = range P
    apply Set.image_injective.mpr E.injective
    rw [← Set.image_comp]
    have he : E ∘ Bfam 1 = H 1 ∘ E := funext fun q => E.apply_symm_apply (H 1 (E q))
    rw [he,Set.image_comp,← cutPath_range_eq_exact_Icc P (unitInterval.le_one s),
      ordered_axis_chart_maps_exact_cut A (unitInterval.le_one s),P.target,
      ordered_axis_chart_maps_full A]
    exact hImage

private theorem reverse_suffix_image_eq_prefix {a b : Plane} (P : Path a b) (s : I) :
    P.symm '' Icc (unitInterval.symm s) 1 = P '' Icc 0 s := by
  ext w
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨unitInterval.symm t,⟨unitInterval.nonneg _,?_⟩,rfl⟩
    change 1 - (t : ℝ) ≤ (s : ℝ)
    have hst : 1 - (s : ℝ) ≤ (t : ℝ) := ht.1
    linarith
  · rintro ⟨t,ht,rfl⟩
    refine ⟨unitInterval.symm t,⟨?_ ,unitInterval.le_one _⟩,?_⟩
    · change 1 - (s : ℝ) ≤ 1 - (t : ℝ)
      exact sub_le_sub_left (show (t : ℝ) ≤ (s : ℝ) from ht.2) 1
    · change P (unitInterval.symm (unitInterval.symm t)) = P t
      rw [unitInterval.symm_symm]

/-- Reverse the given chart, extend in its own prefix, and use the true
time-dependent inverse isotopy to shorten the original arc at its tail.
No arbitrary embedded arc is assumed to be tame. -/
theorem actual_ordered_arc_shorten_in_tail_open {a b : Plane} {P : Path a b}
    (A : OrderedAxisChart P) {s : I} (hs : 0 < s)
    {U : Set Plane} (ho : IsOpen U) (hU : P '' Icc s 1 ⊆ U) :
    ∃ B : ArcCutAmbientIsotopy U,
      B.family 1 b = P s ∧ B.family 1 '' range P = P '' Icc 0 s := by
  have hu : P.symm '' Icc 0 (unitInterval.symm s) ⊆ U := by
    have hE : P.symm '' Icc 0 (unitInterval.symm s) = P '' Icc s 1 := by
      have h := reverse_suffix_image_eq_prefix P.symm (unitInterval.symm s)
      rw [Path.symm_symm,unitInterval.symm_symm] at h
      exact h.symm
    exact hE.symm ▸ hU
  have ht : unitInterval.symm s < 1 := by
    change 1 - (s : ℝ) < 1
    exact sub_lt_self _ hs
  obtain ⟨B,hb,hImage⟩ := actual_ordered_arc_uncrop_in_prefix_open (reverseOrderedAxisChart A) ht ho hu
  refine ⟨B.invert,?_ ,?_⟩
  · change (B.family 1).symm b = P s
    apply (B.family 1).symm_apply_eq.mpr
    have hh : B.family 1 (P s) = b := by simpa only [Path.symm_apply,Function.comp_apply,unitInterval.symm_symm] using hb
    exact hh.symm
  · change (B.family 1).symm '' range P = P '' Icc 0 s
    rw [reverse_suffix_image_eq_prefix P s,Path.symm_range] at hImage
    rw [← hImage,← Set.image_comp]
    rw [(B.family 1).symm_comp_self,Set.image_id]

#print axioms actual_ordered_arc_uncrop_in_prefix_open
#print axioms actual_ordered_arc_shorten_in_tail_open
end CannasHarness.Ch05AxisChartSupportedArcSurgery
