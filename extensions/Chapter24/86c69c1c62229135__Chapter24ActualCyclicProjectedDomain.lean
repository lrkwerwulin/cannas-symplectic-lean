import CannasHarness.Chapter24ActualCyclicRectangleFactor

/-! Cannas §24.2 b004–b005 on the actual projected open Darboux
domain. Local rectangles are glued, not assumed to fill the whole
phase patch. Whole erased-position fibers must be preconnected;
mere connectedness of the original domain does not suffice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace CannasHarness.Chapter24ActualCyclicProjectedDomain
open Chapter24ActualDarbouxReductionRows Chapter24ActualCyclicRectangleFactor

variable {n : ℕ}

def projectedCyclicFamily (U : Set (Full n)) : Set (Reduced n × ℝ) :=
  rectangleFamilyCoordinates '' U

def actualCyclicFiber (U : Set (Full n)) (p : Reduced n × ℝ) : Set ℝ :=
  {a | anchorRealSection a p ∈ U}

private theorem actual_anchor_coordinates (z : Full n) :
    anchorRealSection z.1.2 (rectangleFamilyCoordinates z) = z := by
  obtain ⟨⟨x,a⟩,⟨y,c⟩⟩ := z
  rfl

private theorem actual_position_insert_continuous :
    Continuous (fun p : (Reduced n × ℝ) × ℝ => anchorRealSection p.2 p.1) :=
  (continuous_fst.fst.fst.prodMk continuous_snd).prodMk
    (continuous_fst.fst.snd.prodMk continuous_fst.snd)

/-- A single open rectangle can follow the compact genuine segment
between any two available sections of the same preconnected fiber.
The rectangle persists over nearby values of the level parameter. -/
theorem actual_cyclic_common_rectangle
    {U : Set (Full n)} (hU : IsOpen U) (p : Reduced n × ℝ) (a b : ℝ)
    (hab : uIcc a b ⊆ actualCyclicFiber U p) :
    ∃ O : Set (Reduced n × ℝ), ∃ l u : ℝ,
      IsOpen O ∧ p ∈ O ∧ a ∈ Ioo l u ∧ b ∈ Ioo l u ∧
        cyclicProductRectangle O l u ⊆ U := by
  let V := (fun x : (Reduced n × ℝ) × ℝ => anchorRealSection x.2 x.1) ⁻¹' U
  have hV : IsOpen V := hU.preimage actual_position_insert_continuous
  have hsub : ({p} : Set (Reduced n × ℝ)) ×ˢ uIcc a b ⊆ V := by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    have hqp : q = p := Set.mem_singleton_iff.mp hq
    subst q
    exact hab ht
  obtain ⟨O,S,hO,hS,hp,hAB,hOS⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_uIcc hV hsub
  have hmin : min a b ∈ S := hAB (by simp [uIcc])
  have hmax : max a b ∈ S := hAB (by simp [uIcc])
  obtain ⟨l,d,⟨hl,hd⟩,hlS⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds hmin)
  obtain ⟨c,u,⟨hc,hu⟩,huS⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds hmax)
  have hI : Ioo l u ⊆ S := by
    intro t ht
    by_cases hleft : t < min a b
    · exact hlS ⟨ht.1,hleft.trans hd⟩
    by_cases hright : max a b < t
    · exact huS ⟨hc.trans hright,ht.2⟩
    exact hAB (show t ∈ uIcc a b from ⟨le_of_not_gt hleft,le_of_not_gt hright⟩)
  refine ⟨O,l,u,hO,hp (by simp),⟨hl.trans_le (min_le_left ..),(le_max_left ..).trans_lt hu⟩,
    ⟨hl.trans_le (min_le_right ..),(le_max_right ..).trans_lt hu⟩,?_⟩
  intro z hz
  have h := hOS (show (rectangleFamilyCoordinates z,z.1.2) ∈ O ×ˢ S from ⟨hz.1,hI hz.2⟩)
  change anchorRealSection z.1.2 (rectangleFamilyCoordinates z) ∈ U at h
  rwa [actual_anchor_coordinates] at h

/-- True sections agree not just at one point, but on a common open
family neighborhood and in their ordinary Fréchet derivatives. -/
theorem actual_cyclic_sections_agree_near
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (lastPosition : Full n) = 0)
    (p : Reduced n × ℝ) (a b : ℝ)
    (hab : uIcc a b ⊆ actualCyclicFiber U p) :
    ∃ O : Set (Reduced n × ℝ), IsOpen O ∧ p ∈ O ∧
      MapsTo (anchorRealSection a) O U ∧ MapsTo (anchorRealSection b) O U ∧
      EqOn (anchorHamiltonian H a) (anchorHamiltonian H b) O ∧
      EqOn (fderiv ℝ (anchorHamiltonian H a)) (fderiv ℝ (anchorHamiltonian H b)) O := by
  obtain ⟨O,l,u,hO,hp,ha,hb,hsub⟩ := actual_cyclic_common_rectangle hU p a b hab
  have he := anchorHamiltonian_independent_of_section hO ha hb H (hH.mono hsub)
    (fun z hz => hzero z (hsub hz))
  refine ⟨O,hO,hp,(fun q hq => hsub ⟨hq,ha⟩),(fun q hq => hsub ⟨hq,hb⟩),he,?_⟩
  intro q hq
  have hlocal : anchorHamiltonian H a =ᶠ[𝓝 q] anchorHamiltonian H b :=
    (show ∀ᶠ y in 𝓝 q, y ∈ O from hO.mem_nhds hq).mono fun _ hy => he hy
  exact hlocal.fderiv_eq

theorem projectedCyclicFamily_open {U : Set (Full n)} (hU : IsOpen U) :
    IsOpen (projectedCyclicFamily U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  let p := rectangleFamilyCoordinates z
  let a := z.1.2
  have haa : uIcc a a ⊆ actualCyclicFiber U p := by
    simpa [actualCyclicFiber,p,a,actual_anchor_coordinates] using hz
  obtain ⟨O,l,u,hO,hp,ha,_,hsub⟩ := actual_cyclic_common_rectangle hU p a a haa
  have hOu : O ⊆ projectedCyclicFamily U := by
    intro q hq
    exact ⟨anchorRealSection a q,hsub ⟨hq,ha⟩,rectangleFamilyCoordinates_anchor a q⟩
  exact mem_of_superset (hO.mem_nhds hp) hOu

/-- The descent is intrinsic on any selected part of the real projected
domain, without a connectedness hypothesis at other levels. A chosen
set-theoretic representative is used only for defining a total Lean
function; its formula and its smoothness do not depend on the choice. -/
theorem actual_cyclic_smooth_descent_on_selected_families
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (lastPosition : Full n) = 0)
    (S : Set (Reduced n × ℝ))
    (hconn : ∀ p ∈ S, IsPreconnected (actualCyclicFiber U p)) :
    ∃ K : Reduced n × ℝ → ℝ,
      ContDiffOn ℝ ∞ K (S ∩ projectedCyclicFamily U) ∧
      EqOn H (K ∘ rectangleFamilyCoordinates) (U ∩ rectangleFamilyCoordinates ⁻¹' S) ∧
      (∀ p ∈ S, ∀ a, anchorRealSection a p ∈ U → K p = anchorHamiltonian H a p) ∧
      ∀ L : Reduced n × ℝ → ℝ,
        EqOn H (L ∘ rectangleFamilyCoordinates) (U ∩ rectangleFamilyCoordinates ⁻¹' S) →
          EqOn L K (S ∩ projectedCyclicFamily U) := by
  classical
  let K : Reduced n × ℝ → ℝ := fun p =>
    if hp : p ∈ projectedCyclicFamily U then H (Classical.choose hp) else 0
  have hval (p : Reduced n × ℝ) (hpS : p ∈ S) (a : ℝ) (ha : anchorRealSection a p ∈ U) :
      K p = anchorHamiltonian H a p := by
    have hp : p ∈ projectedCyclicFamily U :=
      ⟨anchorRealSection a p,ha,rectangleFamilyCoordinates_anchor a p⟩
    rw [show K p = H (Classical.choose hp) from dif_pos hp]
    let z : Full n := Classical.choose hp
    have hz : z ∈ U := (Classical.choose_spec hp).1
    have hzp : rectangleFamilyCoordinates z = p := (Classical.choose_spec hp).2
    have hb : z.1.2 ∈ actualCyclicFiber U p := by
      rw [← hzp]
      exact (actual_anchor_coordinates z).symm ▸ hz
    obtain ⟨O,hO,hpO,_,_,he,_⟩ := actual_cyclic_sections_agree_near hU H hH hzero p
      z.1.2 a ((hconn p hpS).ordConnected.uIcc_subset hb ha)
    have h := he hpO
    change H (anchorRealSection z.1.2 p) = anchorHamiltonian H a p at h
    calc
      H z = H (anchorRealSection z.1.2 (rectangleFamilyCoordinates z)) :=
        congrArg H (actual_anchor_coordinates z).symm
      _ = H (anchorRealSection z.1.2 p) := by rw [hzp]
      _ = anchorHamiltonian H a p := h
  refine ⟨K,?_,?_,hval,?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    rintro _ ⟨hpS,z,hz,rfl⟩
    let p := rectangleFamilyCoordinates z
    let a := z.1.2
    have haa : uIcc a a ⊆ actualCyclicFiber U p := by
      simpa [actualCyclicFiber,p,a,actual_anchor_coordinates] using hz
    obtain ⟨O,l,u,hO,hp,ha,_,hsub⟩ := actual_cyclic_common_rectangle hU p a a haa
    refine ⟨O,hO,hp,?_⟩
    exact ((anchorHamiltonian_smooth_on_family ha H (hH.mono hsub)).mono inter_subset_right).congr
      (fun q hq => hval q hq.1.1 a (hsub ⟨hq.2,ha⟩))
  · intro z hz
    have h := hval (rectangleFamilyCoordinates z) hz.2 z.1.2
      ((actual_anchor_coordinates z).symm ▸ hz.1)
    exact (by simpa only [anchorHamiltonian,Function.comp_apply,actual_anchor_coordinates] using h.symm)
  · intro L hL p hp
    obtain ⟨hS,z,hz,rfl⟩ := hp
    have he := hL (show z ∈ U ∩ rectangleFamilyCoordinates ⁻¹' S from ⟨hz,hS⟩)
    exact he.symm.trans (by
      have h := hval (rectangleFamilyCoordinates z) hS z.1.2
        ((actual_anchor_coordinates z).symm ▸ hz)
      simpa only [anchorHamiltonian,Function.comp_apply,actual_anchor_coordinates] using h.symm)

theorem actual_cyclic_smooth_descent_on_projected_domain
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (lastPosition : Full n) = 0)
    (hconn : ∀ p : Reduced n × ℝ, IsPreconnected (actualCyclicFiber U p)) :
    ∃ K : Reduced n × ℝ → ℝ,
      ContDiffOn ℝ ∞ K (projectedCyclicFamily U) ∧
      EqOn H (K ∘ rectangleFamilyCoordinates) U ∧
      (∀ p a, anchorRealSection a p ∈ U → K p = anchorHamiltonian H a p) ∧
      ∀ L : Reduced n × ℝ → ℝ, EqOn H (L ∘ rectangleFamilyCoordinates) U →
        EqOn L K (projectedCyclicFamily U) := by
  simpa only [Set.univ_inter,Set.preimage_univ,Set.inter_univ,Set.mem_univ,true_implies] using
    actual_cyclic_smooth_descent_on_selected_families hU H hH hzero Set.univ (fun p _ => hconn p)

/-- Cannas's actual fixed-level U_red, not a replacement rectangle in
the retained coordinates. Connectedness is required only at this level. -/
theorem actual_fixed_level_projected_cyclic_descent
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (lastPosition : Full n) = 0)
    (c : ℝ) (hconn : ∀ r : Reduced n, IsPreconnected (actualCyclicFiber U (r,c))) :
    let Ured : Set (Reduced n) := {r | ∃ a, fixedSlice a c r ∈ U}
    IsOpen Ured ∧ ∃ K : Reduced n → ℝ, ContDiffOn ℝ ∞ K Ured ∧
      (∀ r a, fixedSlice a c r ∈ U → K r = H (fixedSlice a c r)) ∧
      ∀ L : Reduced n → ℝ, (∀ r a, fixedSlice a c r ∈ U → L r = H (fixedSlice a c r)) →
        EqOn L K Ured := by
  dsimp only
  have he : {r : Reduced n | ∃ a, fixedSlice a c r ∈ U} =
      (fun r : Reduced n => (r,c)) ⁻¹' projectedCyclicFamily U := by
    ext r
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨fixedSlice a c r,ha,rfl⟩
    · rintro ⟨z,hz,hzrc⟩
      change rectangleFamilyCoordinates z = (r,c) at hzrc
      refine ⟨z.1.2,?_⟩
      change anchorRealSection z.1.2 (r,c) ∈ U
      rwa [← hzrc,actual_anchor_coordinates]
  let S : Set (Reduced n × ℝ) := {p | p.2 = c}
  have hConn : ∀ p ∈ S, IsPreconnected (actualCyclicFiber U p) := by
    rintro ⟨r,t⟩ ht
    change t = c at ht
    subst t
    exact hconn r
  obtain ⟨K,hK,_,hval,_⟩ := actual_cyclic_smooth_descent_on_selected_families hU H hH hzero S hConn
  refine ⟨he.symm ▸ (projectedCyclicFamily_open hU).preimage
    (continuous_id.prodMk continuous_const),fun r => K (r,c),?_,
    (fun r a ha => hval (r,c) rfl a ha),?_⟩
  · exact hK.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => ⟨rfl,show r ∈ (fun q : Reduced n => (q,c)) ⁻¹' projectedCyclicFamily U from he ▸ hr⟩)
  · rintro L hL r ⟨a,ha⟩
    exact (hL r a ha).trans (hval (r,c) rfl a ha).symm

#print axioms actual_cyclic_common_rectangle
#print axioms actual_cyclic_sections_agree_near
#print axioms projectedCyclicFamily_open
#print axioms actual_cyclic_smooth_descent_on_selected_families
#print axioms actual_cyclic_smooth_descent_on_projected_domain
#print axioms actual_fixed_level_projected_cyclic_descent
end CannasHarness.Chapter24ActualCyclicProjectedDomain
