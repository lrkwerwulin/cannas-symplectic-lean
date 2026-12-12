import CannasHarness.Chapter18LocalPotentialTopologicalTransport

/-! Extend genuine scalar lifts over closed time prefixes for merely continuous
strip maps. A point of the parameter space needs no local connectedness. -/

set_option autoImplicit false

open Filter Set
open scoped Topology unitInterval

namespace CannasHarness.Smooth.Ch18PathPrimitive

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]

private theorem unit_ball_ordConnected {t a b z : I} {r : ℝ}
    (ha : a ∈ Metric.ball t r) (hb : b ∈ Metric.ball t r)
    (haz : a ≤ z) (hzb : z ≤ b) : z ∈ Metric.ball t r := by
  have hm (u : I) : u ∈ Metric.ball t r ↔ |(u : ℝ) - (t : ℝ)| < r := by
    change dist (u : ℝ) (t : ℝ) < r ↔ _
    rw [Real.dist_eq]
  have ha' := abs_lt.mp ((hm a).mp ha)
  have hb' := abs_lt.mp ((hm b).mp hb)
  exact (hm z).mpr (abs_lt.mpr
    ⟨ha'.1.trans_le (sub_le_sub_right (show (a : ℝ) ≤ (z : ℝ) from haz) (t : ℝ)),
      (sub_le_sub_right (show (z : ℝ) ≤ (b : ℝ) from hzb) (t : ℝ)).trans_lt hb'.2⟩)

private theorem two_sided_prefix_glue (A : LocalPotentialAtlas X) {F : I × B → X}
    (hF : Continuous F) {a b : I} (hab : a ≤ b) {x : B}
    {W V : Set B} (hW : IsOpen W) (hxW : x ∈ W) (hV : IsOpen V) (hxV : x ∈ V)
    {i : X} (hPatch : ∀ t ∈ Icc a b, ∀ y ∈ V, F (t, y) ∈ A.domain i)
    {L : I × B → ℝ} (hL : A.CarriesOn F (Iic a ×ˢ W) L)
    (h0 : ∀ y ∈ W, L (0, y) = 0) :
    ∃ O : Set B, IsOpen O ∧ x ∈ O ∧
      ∃ G : I × B → ℝ, A.CarriesOn F (Iic b ×ˢ O) G ∧ ∀ y ∈ O, G (0, y) = 0 := by
  let c := L (a, x) - A.potential i (F (a, x))
  have hseam := hL.at_index (y := (a, x)) (show (a,x) ∈ Iic a ×ˢ W from ⟨show a ≤ a from le_rfl,hxW⟩)
    hF.continuousAt.continuousWithinAt (hPatch a ⟨le_rfl,hab⟩ x hxV)
  have hsect : Continuous (fun y : B => (a,y)) := continuous_const.prodMk continuous_id
  have hConst : ∀ᶠ y in 𝓝 x, y ∈ W → L (a,y) - A.potential i (F (a,y)) = c := by
    have hh := hsect.continuousAt.eventually (eventually_nhdsWithin_iff.mp hseam)
    filter_upwards [hh] with y hy hyW
    exact hy ⟨show a ≤ a from le_rfl,hyW⟩
  obtain ⟨D, hD, hDo, hxD⟩ := mem_nhds_iff.mp hConst
  let O := (W ∩ V) ∩ D
  have hO : IsOpen O := (hW.inter hV).inter hDo
  have hxO : x ∈ O := ⟨⟨hxW,hxV⟩,hxD⟩
  have hConstO (y : B) (hy : y ∈ O) :
      L (a,y) - A.potential i (F (a,y)) = c := hD hy.2 hy.1.1
  let G := fun z : I × B => if z.1 ≤ a then L z else A.potential i (F z) + c
  refine ⟨O,hO,hxO,G,?_,?_⟩
  · intro z hz
    by_cases hlt : z.1 < a
    · have hzA : z ∈ Iic a ×ˢ W := ⟨hlt.le,hz.2.1.1⟩
      obtain ⟨j,hj,he⟩ := hL z hzA
      refine ⟨j,hj,eventually_nhdsWithin_iff.mpr ?_⟩
      have ht : ∀ᶠ w : I × B in 𝓝 z, w.1 < a :=
        continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)
      filter_upwards [ht,eventually_nhdsWithin_iff.mp he] with w hw hEq hwS
      have hh := hEq ⟨hw.le,hwS.2.1.1⟩
      change L w - A.potential j (F w) = L z - A.potential j (F z) at hh
      simpa only [G,if_pos hw.le,if_pos hlt.le] using hh
    · have hge : a ≤ z.1 := le_of_not_gt hlt
      have hzI : F z ∈ A.domain i := hPatch z.1 ⟨hge,hz.1⟩ z.2 hz.2.1.2
      refine ⟨i,hzI,?_⟩
      by_cases heq : z.1 = a
      · have hzW : z ∈ Iic a ×ˢ W := ⟨heq.le,hz.2.1.1⟩
        have h := hL.at_index hzW hF.continuousAt.continuousWithinAt hzI
        have hc : L z - A.potential i (F z) = c := by
          simpa only [← heq,Prod.eta] using hConstO z.2 hz.2
        refine eventually_nhdsWithin_iff.mpr ?_
        filter_upwards [eventually_nhdsWithin_iff.mp h] with w hw hwO
        by_cases hwA : w.1 ≤ a
        · have hh := hw ⟨hwA,hwO.2.1.1⟩
          change L w - A.potential i (F w) = L z - A.potential i (F z) at hh
          simpa only [G,if_pos hwA,if_pos heq.le] using hh
        · rw [show G w = _ from if_neg hwA, show G z = _ from if_pos heq.le, hc]
          ring
      · have hgt : a < z.1 := lt_of_le_of_ne hge (Ne.symm heq)
        have ht : ∀ᶠ w : I × B in 𝓝 z, a < w.1 :=
          continuous_fst.continuousAt.eventually (lt_mem_nhds hgt)
        filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with w hw
        rw [show G w = _ from if_neg (not_le.mpr hw),
          show G z = _ from if_neg (not_le.mpr hgt)]
        ring
  · intro y hy
    have ha0 : (0:I) ≤ a := a.2.1
    simpa only [G,if_pos ha0] using h0 y hy.1.1

/-- A genuinely continuous strip with constant initial edge has, about every
parameter, a normalized local lift on the entire closed unit-time strip.
The proof extends actual closed time prefixes via open rectangles. -/
theorem actual_local_potential_lift_continuous_strip (A : LocalPotentialAtlas X)
    (F : I × B → X) (hF : Continuous F) (p : X) (h0 : ∀ y, F (0,y) = p) (x : B) :
    ∃ W : Set B, IsOpen W ∧ x ∈ W ∧
      ∃ L : I × B → ℝ, A.CarriesOn F (univ ×ˢ W) L ∧ ∀ y ∈ W, L (0,y) = 0 := by
  let Good := fun a : I => ∃ W : Set B, IsOpen W ∧ x ∈ W ∧
    ∃ L : I × B → ℝ, A.CarriesOn F (Iic a ×ˢ W) L ∧ ∀ y ∈ W, L (0,y) = 0
  have hg0 : Good 0 := by
    refine ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,?_,fun _ _ => rfl⟩
    intro z hz
    have hz0 : z.1 = 0 := le_antisymm hz.1 z.1.2.1
    have hzF : F z = p := by
      simpa only [← hz0,Prod.eta] using h0 z.2
    refine ⟨p,hzF ▸ A.mem_domain p,eventually_nhdsWithin_iff.mpr ?_⟩
    refine Eventually.of_forall fun w hw => ?_
    have hw0 : w.1 = 0 := le_antisymm hw.1 w.1.2.1
    have hwF : F w = p := by
      simpa only [← hw0,Prod.eta] using h0 w.2
    simp only [hzF,hwF]
  have hLoc (a : I) : (fun b => Good b) =ᶠ[𝓝 a] fun _ => Good a := by
    let i := F (a,x)
    have he : F ⁻¹' A.domain i ∈ 𝓝 (a,x) :=
      hF.continuousAt.preimage_mem_nhds ((A.isOpen_domain i).mem_nhds (A.mem_domain i))
    obtain ⟨S,hS,V,hV,hSub⟩ := mem_nhds_prod_iff.mp he
    obtain ⟨V',hVV',hVo,hxV'⟩ := mem_nhds_iff.mp hV
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hS
    have hStep (u v : I) (hu : u ∈ Metric.ball a r) (hv : v ∈ Metric.ball a r) (huv : u ≤ v)
        (hg : Good u) : Good v := by
      obtain ⟨W,hWo,hxW,L,hL,h0L⟩ := hg
      refine two_sided_prefix_glue A hF huv hWo hxW hVo hxV' (i := i) ?_ hL h0L
      intro t ht y hy
      exact hSub ⟨hBall (unit_ball_ordConnected hu hv ht.1 ht.2),hVV' hy⟩
    filter_upwards [Metric.ball_mem_nhds a hr] with b hb
    have ha : a ∈ Metric.ball a r := Metric.mem_ball_self hr
    change Good b = Good a
    apply propext
    rcases le_total a b with hab | hba
    · refine ⟨?_,hStep a b ha hb hab⟩
      rintro ⟨W,hW,hWx,L,hL,hL0⟩
      exact ⟨W,hW,hWx,L,hL.mono (prod_mono (Iic_subset_Iic.mpr hab) (Subset.rfl)),hL0⟩
    · refine ⟨hStep b a hb ha hba,?_⟩
      rintro ⟨W,hW,hWx,L,hL,hL0⟩
      exact ⟨W,hW,hWx,L,hL.mono (prod_mono (Iic_subset_Iic.mpr hba) (Subset.rfl)),hL0⟩
  have hg1 : Good 1 := by rw [scalar_locally_constant_eq Good hLoc 1 0]; exact hg0
  have hTop : Iic (1 : I) = univ := eq_univ_of_forall (fun z => z.2.2)
  simpa only [Good,hTop] using hg1

#print axioms actual_local_potential_lift_continuous_strip

end CannasHarness.Smooth.Ch18PathPrimitive
