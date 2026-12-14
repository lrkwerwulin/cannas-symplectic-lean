import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.Instances.Real.Lemmas

/-! The genuinely connected punctured plane, with projection to its
first coordinate. Its actual zero fiber has two noncompact connected
components, and every nonzero fiber has exactly one, also noncompact.
A base-preserving trivialization of the entire saturated preimage
around zero is therefore impossible. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace
namespace CannasHarness.Smooth.Ch18PuncturedPlane

abbrev Plane := ℝ×ℝ

def puncturedPlaneOpen : Opens Plane :=
  ⟨({0}:Set Plane)ᶜ,isClosed_singleton.isOpen_compl⟩

abbrev PuncturedPlane := ↥puncturedPlaneOpen

def puncturedPlaneProjection (p : PuncturedPlane) : ℝ := p.val.1

abbrev PuncturedPlaneFiber (b : ℝ) := {p : PuncturedPlane // puncturedPlaneProjection p=b}

def fiberY (b : ℝ) (p : PuncturedPlaneFiber b) : ℝ := p.val.val.2

private theorem puncturedPlane_ne (p : PuncturedPlane) : p.val≠0 := p.property

theorem puncturedPlane_connected : ConnectedSpace PuncturedPlane := by
  apply isConnected_iff_connectedSpace.mp
  let A : Set Plane := (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Ioi 0
  let B : Set Plane := (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Ioi 0
  let C : Set Plane := (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Iio 0
  let D : Set Plane := (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Iio 0
  have hA : IsPreconnected A := ((convex_Ioi (0:ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).isPreconnected
  have hB : IsPreconnected B := ((convex_Ioi (0:ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).isPreconnected
  have hC : IsPreconnected C := ((convex_Iio (0:ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).isPreconnected
  have hD : IsPreconnected D := ((convex_Iio (0:ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).isPreconnected
  have hAB : IsPreconnected (A∪B) := IsPreconnected.union (1,1)
    (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<1 by norm_num) hA hB
  have hABC : IsPreconnected ((A∪B)∪C) := IsPreconnected.union (-1,1)
    (Or.inr (show (0:ℝ)<1 by norm_num)) (show (-1:ℝ)<0 by norm_num) hAB hC
  have hABCD : IsPreconnected (((A∪B)∪C)∪D) := IsPreconnected.union (-1,-1)
    (Or.inr (show (-1:ℝ)<0 by norm_num)) (show (-1:ℝ)<0 by norm_num) hABC hD
  have he : (puncturedPlaneOpen:Set Plane)=((A∪B)∪C)∪D := by
    ext p
    change p≠0 ↔ (((0<p.1 ∨ 0<p.2) ∨ p.1<0) ∨ p.2<0)
    constructor
    · intro hn
      by_contra! h
      exact hn (Prod.ext (le_antisymm h.1.1.1 h.1.2) (le_antisymm h.1.1.2 h.2))
    · rintro h rfl
      simp only [Prod.fst_zero,Prod.snd_zero,lt_self_iff_false,or_self] at h
  rw [he]
  exact ⟨⟨(1,0),Or.inl (Or.inl (Or.inl (by norm_num : (0:ℝ)<1)))⟩,hABCD⟩

def puncturedFiberFromY (b y : ℝ) (hy : ((b,y):Plane)≠0) : PuncturedPlaneFiber b :=
  ⟨⟨(b,y),hy⟩,rfl⟩

theorem fiberY_continuous (b : ℝ) : Continuous (fiberY b) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

def puncturedFiberVerticalHomeomorph (b : ℝ) :
    PuncturedPlaneFiber b ≃ₜ {y : ℝ // ((b,y):Plane)≠0} where
  toFun p := ⟨fiberY b p, by
    have he : ((b,fiberY b p):Plane)=p.val.val := Prod.ext p.property.symm rfl
    exact he ▸ puncturedPlane_ne p.val⟩
  invFun y := puncturedFiberFromY b y.val y.property
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext p.property.symm rfl))
  right_inv y := Subtype.ext rfl
  continuous_toFun := (fiberY_continuous b).subtype_mk _
  continuous_invFun := ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

theorem fiberY_isInducing (b : ℝ) : IsInducing (fiberY b) :=
  IsInducing.subtypeVal.comp (puncturedFiberVerticalHomeomorph b).isInducing

theorem fiberY_image_univ_ne_zero {b : ℝ} (hb : b≠0) :
    fiberY b '' (univ:Set (PuncturedPlaneFiber b))=univ := by
  apply eq_univ_of_univ_subset
  intro y _
  exact ⟨puncturedFiberFromY b y (fun h => hb (congrArg Prod.fst h)),mem_univ _,rfl⟩

theorem puncturedNonzeroFiber_connected {b : ℝ} (hb : b≠0) :
    ConnectedSpace (PuncturedPlaneFiber b) := by
  have hI : IsPreconnected (fiberY b '' (univ:Set (PuncturedPlaneFiber b))) := by
    rw [fiberY_image_univ_ne_zero hb]
    exact isPreconnected_univ
  letI : PreconnectedSpace (PuncturedPlaneFiber b) :=
    ⟨(fiberY_isInducing b).isPreconnected_image.mp hI⟩
  exact { toNonempty := ⟨puncturedFiberFromY b 0 (fun h => hb (congrArg Prod.fst h))⟩ }

def positiveHalf : Set (PuncturedPlaneFiber 0) := {p | 0<fiberY 0 p}
def negativeHalf : Set (PuncturedPlaneFiber 0) := {p | fiberY 0 p<0}

def positivePoint : PuncturedPlaneFiber 0 :=
  puncturedFiberFromY 0 1 (fun h => one_ne_zero (congrArg Prod.snd h))
def negativePoint : PuncturedPlaneFiber 0 :=
  puncturedFiberFromY 0 (-1) (fun h => neg_ne_zero.mpr one_ne_zero (congrArg Prod.snd h))

theorem zeroFiber_y_ne_zero (p : PuncturedPlaneFiber 0) : fiberY 0 p≠0 := by
  intro hy
  exact puncturedPlane_ne p.val (Prod.ext p.property hy)

theorem fiberY_image_positive : fiberY 0 '' positiveHalf=Ioi 0 := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro hy
    exact ⟨puncturedFiberFromY 0 y (fun h => (ne_of_gt hy) (congrArg Prod.snd h)),hy,rfl⟩

theorem fiberY_image_negative : fiberY 0 '' negativeHalf=Iio 0 := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro hy
    exact ⟨puncturedFiberFromY 0 y (fun h => (ne_of_lt hy) (congrArg Prod.snd h)),hy,rfl⟩

theorem zeroFiber_component_pos (p : PuncturedPlaneFiber 0) (hp : 0<fiberY 0 p) :
    connectedComponent p=positiveHalf := by
  have hP : IsPreconnected positiveHalf := (fiberY_isInducing 0).isPreconnected_image.mp (by
    rw [fiberY_image_positive]
    exact isPreconnected_Ioi)
  apply Subset.antisymm _ (hP.subset_connectedComponent hp)
  intro q hq
  change 0<fiberY 0 q
  by_contra! h
  have hq' : fiberY 0 q<0 := lt_of_le_of_ne h (zeroFiber_y_ne_zero q)
  have hImg : IsPreconnected (fiberY 0 '' connectedComponent p) :=
    isPreconnected_connectedComponent.image _ (fiberY_continuous 0).continuousOn
  have hOrd := isPreconnected_iff_ordConnected.mp hImg
  obtain ⟨u,_,hu⟩ := hOrd.out (mem_image_of_mem _ hq)
    (mem_image_of_mem _ mem_connectedComponent) (show (0:ℝ)∈Icc (fiberY 0 q) (fiberY 0 p) from ⟨hq'.le,hp.le⟩)
  exact zeroFiber_y_ne_zero u hu

theorem zeroFiber_component_neg (p : PuncturedPlaneFiber 0) (hp : fiberY 0 p<0) :
    connectedComponent p=negativeHalf := by
  have hN : IsPreconnected negativeHalf := (fiberY_isInducing 0).isPreconnected_image.mp (by
    rw [fiberY_image_negative]
    exact isPreconnected_Iio)
  apply Subset.antisymm _ (hN.subset_connectedComponent hp)
  intro q hq
  change fiberY 0 q<0
  by_contra! h
  have hq' : 0<fiberY 0 q := lt_of_le_of_ne h (Ne.symm (zeroFiber_y_ne_zero q))
  have hImg : IsPreconnected (fiberY 0 '' connectedComponent p) :=
    isPreconnected_connectedComponent.image _ (fiberY_continuous 0).continuousOn
  have hOrd := isPreconnected_iff_ordConnected.mp hImg
  obtain ⟨u,_,hu⟩ := hOrd.out (mem_image_of_mem _ mem_connectedComponent)
    (mem_image_of_mem _ hq) (show (0:ℝ)∈Icc (fiberY 0 p) (fiberY 0 q) from ⟨hp.le,hq'.le⟩)
  exact zeroFiber_y_ne_zero u hu

theorem zeroFiber_exactly_two_components :
    connectedComponent positivePoint=positiveHalf ∧ connectedComponent negativePoint=negativeHalf ∧
      positiveHalf≠negativeHalf ∧
      ∀ p : PuncturedPlaneFiber 0, connectedComponent p=positiveHalf ∨ connectedComponent p=negativeHalf := by
  have hp : 0<fiberY 0 positivePoint := by norm_num [positivePoint,fiberY,puncturedFiberFromY]
  have hn : fiberY 0 negativePoint<0 := by norm_num [negativePoint,fiberY,puncturedFiberFromY]
  refine ⟨zeroFiber_component_pos positivePoint hp,zeroFiber_component_neg negativePoint hn,?_,?_⟩
  · intro he
    have hBad : positivePoint∈negativeHalf := he ▸ (show positivePoint∈positiveHalf from hp)
    exact (not_lt_of_ge hp.le) hBad
  · intro p
    rcases lt_or_gt_of_ne (zeroFiber_y_ne_zero p) with hp' | hp'
    · exact Or.inr (zeroFiber_component_neg p hp')
    · exact Or.inl (zeroFiber_component_pos p hp')

theorem zeroFiber_not_preconnected : ¬PreconnectedSpace (PuncturedPlaneFiber 0) := by
  intro h
  have hc : connectedComponent positivePoint=univ :=
    eq_univ_of_univ_subset (h.isPreconnected_univ.subset_connectedComponent (mem_univ _))
  have hn : negativePoint∈positiveHalf := zeroFiber_exactly_two_components.1 ▸ hc.symm ▸ mem_univ _
  change (0:ℝ)< -1 at hn
  norm_num at hn

theorem everyPuncturedFiber_component_not_compact (b : ℝ) (p : PuncturedPlaneFiber b) :
    ¬IsCompact (connectedComponent p) := by
  intro hC
  have h := hC.image (fiberY_continuous b)
  by_cases hb : b=0
  · subst b
    rcases zeroFiber_exactly_two_components.2.2.2 p with hp | hp
    · rw [hp,fiberY_image_positive] at h
      obtain ⟨u,hu⟩ := h.bddAbove
      have hgt : max u 0+1∈Ioi (0:ℝ) := by change 0<max u 0+1; linarith [le_max_right u 0]
      have hd := hu hgt
      linarith [le_max_left u 0]
    · rw [hp,fiberY_image_negative] at h
      obtain ⟨u,hu⟩ := h.bddBelow
      have hlt : min u 0-1∈Iio (0:ℝ) := by change min u 0-1<0; linarith [min_le_right u 0]
      have hd := hu hlt
      linarith [min_le_left u 0]
  · letI := puncturedNonzeroFiber_connected hb
    have hc : connectedComponent p=univ :=
      eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (mem_univ p))
    rw [hc,fiberY_image_univ_ne_zero hb] at h
    obtain ⟨u,hu⟩ := h.bddAbove
    have hd := hu (show u+1∈(univ:Set ℝ) from mem_univ _)
    linarith

def PuncturedPlaneSaturatedTrivialAtZero : Prop :=
  ∃ U : Opens ℝ, (0:ℝ)∈U ∧
    ∃ e : {p : PuncturedPlane // puncturedPlaneProjection p∈U} ≃ₜ (U × PuncturedPlaneFiber 0),
      ∀ p, (e p).1.val=puncturedPlaneProjection p.val

theorem no_puncturedPlane_saturated_triviality_at_zero : ¬PuncturedPlaneSaturatedTrivialAtZero := by
  rintro ⟨U,h0,e,he⟩
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp U.isOpen 0 h0
  let b := ε/2
  have hbP : 0<b := half_pos hε
  have hb : b∈U := hB (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hbP]; exact half_lt_self hε)
  let f : PuncturedPlaneFiber b→{p : PuncturedPlane // puncturedPlaneProjection p∈U} :=
    fun p => ⟨p.val,p.property.symm ▸ hb⟩
  let g : PuncturedPlaneFiber b→PuncturedPlaneFiber 0 := fun p => (e (f p)).2
  have hg : Continuous g := continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hS : Surjective g := by
    intro q
    let p := e.symm (⟨b,hb⟩,q)
    have hE : e p=(⟨b,hb⟩,q) := e.apply_symm_apply _
    have hp : puncturedPlaneProjection p.val=b := (he p).symm.trans (congrArg (fun z => z.1.val) hE)
    let v : PuncturedPlaneFiber b := ⟨p.val,hp⟩
    have hv : f v=p := Subtype.ext rfl
    exact ⟨v,(congrArg (fun z => (e z).2) hv).trans (congrArg Prod.snd hE)⟩
  letI := puncturedNonzeroFiber_connected (ne_of_gt hbP)
  have hh : IsPreconnected (g '' (univ:Set (PuncturedPlaneFiber b))) :=
    isPreconnected_univ.image _ hg.continuousOn
  rw [Set.image_univ,hS.range_eq] at hh
  exact zeroFiber_not_preconnected ⟨hh⟩

#print axioms puncturedPlane_connected
#print axioms puncturedNonzeroFiber_connected
#print axioms zeroFiber_exactly_two_components
#print axioms everyPuncturedFiber_component_not_compact
#print axioms no_puncturedPlane_saturated_triviality_at_zero
end CannasHarness.Smooth.Ch18PuncturedPlane
