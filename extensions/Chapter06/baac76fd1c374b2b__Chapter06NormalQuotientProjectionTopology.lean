import CannasHarness.Chapter06LiteralNormalVectorBundle
import Mathlib.Topology.FiberBundle.Constructions

/-! The native topology constructed on the literal normal quotient is
the quotient topology of the actual pulled-back ambient tangent bundle.
The literal quotient projection is continuous and has genuine local
continuous right inverses on the normal trivialization patches. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Ch06NormalQuotient
variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℝ,F) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
local notation "IX" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F

abbrev AmbientAlong (i : X→Y) :=
  TotalSpace E (i *ᵖ (TangentSpace IY : Y→Type _))

variable {i : X→Y}
local notation "NB" => ActualNormalTotal (F:=F) (E:=E) i
local notation "AB" => AmbientAlong (E:=E) i
local notation "NF" => ActualNormalFiber (F:=F) (E:=E) i
local notation "TF" => (TangentSpace IY : Y→Type _)

def normalQuotientProjection (i : X→Y) : AmbientAlong (E:=E) i→ActualNormalTotal (F:=F) (E:=E) i :=
  fun z => ⟨z.proj, Submodule.Quotient.mk z.snd⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,F) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y] in
theorem normalQuotientProjection_surj (i : X→Y) :
    Surjective (normalQuotientProjection (F:=F) (E:=E) i) := by
  rintro ⟨x,u⟩
  obtain ⟨v,hv⟩ := Submodule.Quotient.mk_surjective (tangentImage (F:=F) (E:=E) i x) u
  exact ⟨⟨x,v⟩,congrArg (TotalSpace.mk x) hv⟩

variable (h : NativeImmersion (F:=F) (E:=E) i)

def ambientPulledTrivialization (p : X) : Trivialization E (π E (i *ᵖ TF)) :=
  (trivializationAt E TF (i p)).pullback (⟨i,h.smooth.continuous⟩ : C(X,Y))

def actualNormalTrivialization (p : X) :
    letI := (actualNormalPrebundle h).totalSpaceTopology
    Trivialization Q (π Q NF) :=
  (actualNormalPrebundle h).trivializationOfMemPretrivializationAtlas
    (e:=normalPretrivialization h p) (mem_range_self p)

theorem normalQuotientProjection_coordinate (p : X) (z : AB)
    (hz : z.proj∈normalQuotientPatch h p) :
    (normalPretrivialization h p (normalQuotientProjection (F:=F) (E:=E) i z)).2 =
      fixedNormalProjection h p z.proj ((ambientPulledTrivialization h p z).2) := by
  rcases z with ⟨x,v⟩
  rw [normalQuotientProjection,normalPretrivialization_fiber h p x hz,actualNormalFiberChart_mk]
  change normalCoordinateLinear h p x hz v =
    fixedNormalProjection h p x ((trivializationAt E TF (i p)) (⟨i x,v⟩ : TangentBundle IY Y)).2
  rw [actualTangentChart_bundle (i p) (i x) hz.1.2]
  rfl

theorem actual_normal_quotient_projection_continuous :
    letI := (actualNormalPrebundle h).totalSpaceTopology
    Continuous (normalQuotientProjection (F:=F) (E:=E) i) := by
  let A := actualNormalPrebundle h
  letI := A.totalSpaceTopology
  letI := A.toFiberBundle
  apply continuous_iff_continuousAt.mpr
  intro z
  let p := z.proj
  have hbase : Continuous (π E (i *ᵖ TF)) := Pullback.continuous_proj E TF i
  have hp : p∈normalQuotientPatch h p := normalQuotientPatch_center h p
  have hF := (fixedNormalProjection_smooth h p).continuousOn.continuousAt
    ((normalQuotientPatch_open h p).mem_nhds hp)
  let t := ambientPulledTrivialization h p
  have ht : z∈t.source := hp.1.2
  have htC := t.continuousOn.continuousAt (t.open_source.mem_nhds ht)
  have hEt : ∀ᶠ w : AB in 𝓝 z,w.proj∈normalQuotientPatch h p :=
    hbase.continuousAt.preimage_mem_nhds ((normalQuotientPatch_open h p).mem_nhds hp)
  have hFz := hF.comp hbase.continuousAt
  have hcz := continuous_snd.continuousAt.comp htC
  have hc : ContinuousAt (fun w : AB => fixedNormalProjection h p w.proj ((t w).2)) z :=
    isBoundedBilinearMap_apply.continuous.continuousAt.comp (hFz.prodMk hcz)
  apply (FiberBundle.continuousAt_totalSpace Q _).mpr
  refine ⟨hbase.continuousAt,?_⟩
  apply hc.congr
  filter_upwards [hEt] with w hw
  exact (normalQuotientProjection_coordinate h p w hw).symm

def normalQuotientLocalSection (p : X) (u : NB) : AB :=
  (ambientPulledTrivialization h p).toPartialEquiv.symm
    (u.proj,fixedNormalInclusion h p ((normalPretrivialization h p u).2))

theorem normalQuotientLocalSection_continuousOn (p : X) :
    letI := (actualNormalPrebundle h).totalSpaceTopology
    ContinuousOn (normalQuotientLocalSection h p)
      {u : NB | u.proj∈normalQuotientPatch h p} := by
  let A := actualNormalPrebundle h
  letI := A.totalSpaceTopology
  letI := A.toFiberBundle
  let d := actualNormalTrivialization h p
  let t := ambientPulledTrivialization h p
  let U : Set NB := {u | u.proj∈normalQuotientPatch h p}
  have hf : ContinuousOn (fun u : NB=>u.proj) U :=
    (FiberBundle.continuous_proj (F:=Q) (E:=NF)).continuousOn
  have hd : ContinuousOn (fun u : NB=>((normalPretrivialization h p u).2)) U :=
    continuous_snd.comp_continuousOn d.continuousOn
  have hh : ContinuousOn (fun u : NB => (u.proj,fixedNormalInclusion h p
      ((normalPretrivialization h p u).2))) U :=
    hf.prodMk ((fixedNormalInclusion h p).continuous.comp_continuousOn hd)
  refine (t.continuousOn_symm.comp hh (fun u hu => ⟨hu.1.2,mem_univ _⟩)).congr ?_
  intro u hu
  exact (t.mk_symm (b:=u.proj) hu.1.2 (fixedNormalInclusion h p ((normalPretrivialization h p u).2))).symm

theorem normalQuotientLocalSection_right_inv (p : X) (u : NB)
    (hu : u.proj∈normalQuotientPatch h p) :
    normalQuotientProjection (F:=F) (E:=E) i (normalQuotientLocalSection h p u)=u := by
  let t := ambientPulledTrivialization h p
  let d := normalPretrivialization h p
  let v : X×E := (u.proj,fixedNormalInclusion h p (d u).2)
  let y := normalQuotientLocalSection h p u
  have hv : v∈t.target := ⟨hu.1.2,mem_univ _⟩
  have hy := t.map_target hv
  have hty : t y=v := t.apply_symm_apply hv
  have he : y.proj=u.proj :=
    (t.coe_fst hy).symm.trans (congrArg Prod.fst hty)
  have hb : y.proj∈normalQuotientPatch h p := he.symm ▸ hu
  have hb' : normalQuotientProjection (F:=F) (E:=E) i y∈d.source := hb
  apply d.toPartialEquiv.injOn hb' hu
  apply Prod.ext
  · exact he
  · change (normalPretrivialization h p (normalQuotientProjection (F:=F) (E:=E) i y)).2=(d u).2
    rw [normalQuotientProjection_coordinate h p y hb]
    have htv : (t y).2=fixedNormalInclusion h p (d u).2 := congrArg Prod.snd hty
    change fixedNormalProjection h p y.proj ((t y).2)=(d u).2
    rw [htv]
    exact (chosenSplit h p).out_inc (normalQuotientPatch_invertible h p hb) (d u).2

theorem actual_normal_quotient_projection_isQuotientMap :
    letI := (actualNormalPrebundle h).totalSpaceTopology
    IsQuotientMap (normalQuotientProjection (F:=F) (E:=E) i) := by
  let A := actualNormalPrebundle h
  letI := A.totalSpaceTopology
  letI := A.toFiberBundle
  let m := normalQuotientProjection (F:=F) (E:=E) i
  refine ⟨(isCoinducing_iff).mpr ?_,normalQuotientProjection_surj (F:=F) (E:=E) i⟩
  intro S
  refine ⟨?_,fun hS=>hS.preimage (actual_normal_quotient_projection_continuous h)⟩
  intro hS
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  let p := u.proj
  let U : Set NB := {u | u.proj∈normalQuotientPatch h p}
  have hU : IsOpen U := (normalQuotientPatch_open h p).preimage
    (FiberBundle.continuous_proj (F:=Q) (E:=NF))
  have huU : u∈U := normalQuotientPatch_center h p
  let j := normalQuotientLocalSection h p
  have hj := (normalQuotientLocalSection_continuousOn h p).continuousAt (hU.mem_nhds huU)
  have hV : j u∈m ⁻¹' S := by
    change normalQuotientProjection (F:=F) (E:=E) i (normalQuotientLocalSection h p u)∈S
    rw [normalQuotientLocalSection_right_inv h p u huU]
    exact hu
  have hT := hj.preimage_mem_nhds (hS.mem_nhds hV)
  exact Filter.mem_of_superset (Filter.inter_mem hT (hU.mem_nhds huU)) fun v hv => by
    have hv' : normalQuotientProjection (F:=F) (E:=E) i (normalQuotientLocalSection h p v)∈S := hv.1
    rwa [normalQuotientLocalSection_right_inv h p v hv.2] at hv'

#print axioms actual_normal_quotient_projection_continuous
#print axioms normalQuotientLocalSection_right_inv
#print axioms actual_normal_quotient_projection_isQuotientMap
end CannasHarness.Ch06NormalQuotient
