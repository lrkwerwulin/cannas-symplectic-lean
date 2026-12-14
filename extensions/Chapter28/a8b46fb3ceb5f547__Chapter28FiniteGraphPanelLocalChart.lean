import CannasHarness.Chapter28FinitePolyhedralUnionCone

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28FiniteGraphPanelLocalChart
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (P : ι → Set E) (height : ι → E → ℝ)

def graphPanel (i : ι) : Set (E × ℝ) := (fun v => (v,height i v)) '' P i

def graphPanelCarrier : Set (E × ℝ) := ⋃ i, graphPanel P height i

abbrev GraphPanelSpace := ↥(graphPanelCarrier P height)

local notation "X" => GraphPanelSpace P height

def graphPanelProjection (x : X) : E := x.val.1

local notation "f" => graphPanelProjection P height

def graphPanelPoint (i : ι) (v : P i) : X :=
  ⟨(v.val,height i v.val),mem_iUnion.mpr ⟨i,v.val,v.property,rfl⟩⟩

local notation "u" => graphPanelPoint P height

omit [NormedSpace ℝ E] in
theorem graphPanelProjection_continuous : Continuous f :=
  continuous_fst.comp continuous_subtype_val

omit [NormedSpace ℝ E] in
theorem graphPanelPoint_continuous (i : ι) (hh : Continuous (height i)) : Continuous (u i) :=
  (continuous_subtype_val.prodMk (hh.comp continuous_subtype_val)).subtype_mk _

omit [NormedSpace ℝ E] in
theorem graphPanelCarrier_compact [Finite ι] (hc : ∀ i, IsCompact (P i))
    (hh : ∀ i, Continuous (height i)) : IsCompact (graphPanelCarrier P height) :=
  isCompact_iUnion fun i => (hc i).image (continuous_id.prodMk (hh i))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem graphPanelProjection_range : range f = ⋃ i, P i := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,t,ht,he⟩ := mem_iUnion.mp x.property
    have hf : t = f x := congrArg Prod.fst he
    exact mem_iUnion.mpr ⟨i,hf ▸ ht⟩
  · intro hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    exact ⟨u i ⟨v,hi⟩,rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem graphPanelPoint_mem_range_iff (i : ι) (x : X) :
    x ∈ range (u i) ↔ x.val ∈ graphPanel P height i := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,v.property,rfl⟩
  · rintro ⟨v,hv,hx⟩
    exact ⟨⟨v,hv⟩,Subtype.ext hx⟩

def graphPanelActiveTarget (x : X) : Set E :=
  ⋃ i : {i : ι // x ∈ range (u i)}, P i.val

local notation "A" => graphPanelActiveTarget P height

/-- In the literal finite graph carrier, a locally injective
projection and the actual positive cone of the panels through x
give a centered homeomorphic chart. The inverse uses the compact
restriction of the very same projection. -/
theorem exists_graphPanelCenteredConeChart [Finite ι]
    (hc : ∀ i, IsCompact (P i)) (hh : ∀ i, Continuous (height i)) (x : X)
    (hLocal : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U)
    (C : Set E) (hScale : ∀ ⦃d : E⦄, d ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • d ∈ C)
    (ε : ℝ) (hε : 0 < ε)
    (hCone : ∀ d ∈ Metric.ball 0 ε, (f x+d ∈ A x ↔ d ∈ C)) :
    ∃ w : OriginalOrbitCenteredConeChart f x, w.cone = C := by
  classical
  obtain ⟨U,hU,hxU,hInj⟩ := hLocal
  let I := {i : ι // x ∈ range (u i)}
  let J := {i : ι // x ∉ range (u i)}
  have hcRange (i : ι) : IsCompact (range (u i)) := by
    letI : CompactSpace (P i) := isCompact_iff_compactSpace.mp (hc i)
    exact isCompact_range (graphPanelPoint_continuous P height i (hh i))
  let K : Set X := ⋃ i : I, range (u i.val)
  let Bad : Set X := ⋃ j : J, range (u j.val)
  have hK : IsCompact K := isCompact_iUnion fun i => hcRange i.val
  have hBad : IsClosed Bad := (isCompact_iUnion fun j : J => hcRange j.val).isClosed
  let N : Set X := U ∩ Badᶜ
  have hN : IsOpen N := hU.inter hBad.isOpen_compl
  have hxN : x ∈ N := ⟨hxU,fun hx => by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact j.property hj⟩
  have hNK : N ⊆ K := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp y.property
    have him := (graphPanelPoint_mem_range_iff P height i y).mpr hi
    by_cases hx : x ∈ range (u i)
    · exact mem_iUnion.mpr ⟨⟨i,hx⟩,him⟩
    · exact (hy.2 (mem_iUnion.mpr ⟨⟨i,hx⟩,him⟩)).elim
  have hOp (i : I) : ∃ V : Set E, IsOpen V ∧ f x ∈ V ∧
      (Subtype.val : P i.val → E) ⁻¹' V = (u i.val) ⁻¹' N := by
    have hi := hN.preimage (graphPanelPoint_continuous P height i.val (hh i.val))
    obtain ⟨V,hV,hEq⟩ := isOpen_induced_iff.mp hi
    obtain ⟨v,hv⟩ := i.property
    refine ⟨V,hV,?_,hEq⟩
    have hf : v.val = f x := congrArg f hv
    rw [← hf]
    have hm : v ∈ (Subtype.val : P i.val → E) ⁻¹' V := by
      rw [hEq]
      change u i.val v ∈ N
      rwa [hv]
    exact hm
  choose V hV hpV hEq using hOp
  have hIntOp : IsOpen (⋂ i : I, V i) := isOpen_iInter_of_finite hV
  have hpInt : f x ∈ ⋂ i : I, V i := mem_iInter.mpr hpV
  obtain ⟨δ,hδ,hSmall⟩ := Metric.isOpen_iff.mp hIntOp (f x) hpInt
  let ρ := min (δ/2) (ε/2)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (half_pos hε)
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let K₀ : Set X := K ∩ f ⁻¹' Metric.closedBall (f x) ρ
  have hK₀ : IsCompact K₀ :=
    hK.inter_right (Metric.isClosed_closedBall.preimage (graphPanelProjection_continuous P height))
  have hKN : K₀ ⊆ N := by
    rintro y ⟨hyK,hyBall⟩
    obtain ⟨i,v,rfl⟩ := mem_iUnion.mp hyK
    have hpV' : v.val ∈ V i := mem_iInter.mp (hSmall (Metric.closedBall_subset_ball hρδ hyBall)) i
    have hm : v ∈ (Subtype.val : P i.val → E) ⁻¹' V i := hpV'
    rw [hEq i] at hm
    exact hm
  let H := f '' K₀
  let g : K₀ → H := fun y => ⟨f y.val,⟨y.val,y.property,rfl⟩⟩
  have hg : Continuous g := ((graphPanelProjection_continuous P height).comp continuous_subtype_val).subtype_mk _
  have hginj : Injective g := fun a b hab => Subtype.ext
    (hInj (hKN a.property).1 (hKN b.property).1 (congrArg Subtype.val hab))
  have hgsur : Surjective g := by
    rintro ⟨v,y,hy,hvy⟩
    exact ⟨⟨y,hy⟩,Subtype.ext hvy⟩
  letI : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  let e : ↥K₀ ≃ₜ ↥H := (Equiv.ofBijective g ⟨hginj,hgsur⟩).toHomeomorphOfContinuousClosed hg hg.isClosedMap
  let S : Set X := N ∩ f ⁻¹' Metric.ball (f x) ρ
  let T : Set E := C ∩ Metric.ball 0 ρ
  have hShift (v : E) : v ∈ Metric.ball (f x) ρ ↔ v-f x ∈ Metric.ball (0 : E) ρ := by
    rw [Metric.mem_ball,mem_ball_zero_iff,dist_eq_norm]
  have hUnshift (d : E) (hd : d ∈ Metric.ball 0 ρ) : f x+d ∈ Metric.ball (f x) ρ := by
    apply (hShift _).mpr
    rwa [add_sub_cancel_left]
  have hSX : x ∈ S := ⟨hxN,Metric.mem_ball_self hρ⟩
  have hSopen : IsOpen S := hN.inter (Metric.isOpen_ball.preimage (graphPanelProjection_continuous P height))
  have hForward (y : S) : f y.val-f x ∈ T := by
    have hd := (hShift _).mp y.property.2
    obtain ⟨i,v,hv⟩ := mem_iUnion.mp (hNK y.property.1)
    refine ⟨(hCone _ (Metric.ball_subset_ball hρε.le hd)).mp ?_,hd⟩
    have hf : f y.val = v.val := (congrArg f hv).symm
    rw [← add_sub_assoc,add_sub_cancel_left,hf]
    exact mem_iUnion.mpr ⟨i,v.property⟩
  have hBack (d : T) : f x + d.val ∈ H := by
    have ha := (hCone _ (Metric.ball_subset_ball hρε.le d.property.2)).mpr d.property.1
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    let y := u i.val ⟨f x+d.val,hi⟩
    exact ⟨y,⟨mem_iUnion.mpr ⟨i,⟨⟨_,hi⟩,rfl⟩⟩,
      Metric.ball_subset_closedBall (hUnshift _ d.property.2)⟩,rfl⟩
  let j : T → H := fun d => ⟨f x+d.val,hBack d⟩
  have hj : Continuous j := (continuous_const.add continuous_subtype_val).subtype_mk _
  have hProj (d : T) : f (e.symm (j d)).val = f x+d.val := by
    exact congrArg Subtype.val (e.apply_symm_apply (j d))
  have hSrc (d : T) : (e.symm (j d)).val ∈ S :=
    ⟨hKN (e.symm (j d)).property,by
      change f (e.symm (j d)).val ∈ Metric.ball (f x) ρ
      rw [hProj]
      exact hUnshift _ d.property.2⟩
  let F : S → T := fun y => ⟨f y.val-f x,hForward y⟩
  let B : T → S := fun d => ⟨(e.symm (j d)).val,hSrc d⟩
  let chart : ↥S ≃ₜ ↥T :=
    { toFun := F
      invFun := B
      left_inv := fun y => Subtype.ext (hInj ((B (F y)).property.1).1 (y.property.1).1
        (by
          change f (e.symm (j (F y))).val = f y.val
          rw [hProj]
          change f x+(f y.val-f x)=f y.val
          rw [← add_sub_assoc,add_sub_cancel_left]))
      right_inv := fun d => Subtype.ext (by
        change f (e.symm (j d)).val-f x=d.val
        rw [hProj,add_sub_cancel_left])
      continuous_toFun := (((graphPanelProjection_continuous P height).comp continuous_subtype_val).sub
        continuous_const).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp e.symm.continuous).comp hj).subtype_mk _ }
  exact ⟨⟨S,hSopen,hSX,C,hScale,ρ,hρ,chart,fun _ => rfl⟩,rfl⟩

#print axioms graphPanelProjection_continuous
#print axioms graphPanelPoint_continuous
#print axioms graphPanelCarrier_compact
#print axioms graphPanelProjection_range
#print axioms graphPanelPoint_mem_range_iff
#print axioms exists_graphPanelCenteredConeChart
end CannasHarness.Chapter28FiniteGraphPanelLocalChart
