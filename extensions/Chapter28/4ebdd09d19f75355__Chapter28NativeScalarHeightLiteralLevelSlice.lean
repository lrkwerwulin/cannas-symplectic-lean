import CannasHarness.Chapter28NativeScalarHeightLocalChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2450000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLocalChart

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]
variable {h : N → ℝ} {p : N}
local notation "IE" => 𝓘(ℝ,E)
local notation "K" => NativeScalarHeightKernel (E:=E) h p

/-- The original scalar level as a literal inherited subset of N. -/
def nativeScalarHeightLevel (h : N → ℝ) (p : N) : Set N := {q | h q = h p}

local notation "S" => nativeScalarHeightLevel h p
variable (A : NativeScalarHeightLocalChart (E:=E) h p)

theorem nativeScalarHeightLocalChart_level_iff (q : N) (hq : q ∈ A.chart.source) :
    q ∈ S ↔ (A.chart q).1 = 0 := by
  have hF := A.height_coordinate q hq
  change h q = h p ↔ (A.chart q).1 = 0
  constructor
  · intro he
    exact add_left_cancel (hF.symm.trans (he.trans (add_zero (h p)).symm))
  · intro he
    exact hF.trans (by rw [he,add_zero])

/-- The true ambient chart sends the actual level part of its source
onto exactly its actual open target intersected with the zero slice. -/
theorem nativeScalarHeightLocalChart_level_image :
    A.chart '' (A.chart.source ∩ S) = A.chart.target ∩ {y | y.1 = 0} := by
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨A.chart.map_source hq.1,(nativeScalarHeightLocalChart_level_iff A q hq.1).mp hq.2⟩
  · intro hy
    have hx := A.chart.map_target hy.1
    have hqy := A.chart.right_inv hy.1
    refine ⟨A.chart.symm y,⟨hx,(nativeScalarHeightLocalChart_level_iff A _ hx).mpr ?_⟩,hqy⟩
    exact (congrArg Prod.fst hqy).trans hy.2

/-- A chart on the actual level with its inherited topology, and
exact readout in the primary ambient chart. No global level atlas
is installed or supplied. -/
structure NativeScalarHeightLevelSlice where
  chart : OpenPartialHomeomorph S K
  center_mem : (⟨p,rfl⟩ : S) ∈ chart.source
  center_zero : chart ⟨p,rfl⟩ = 0
  source_eq : chart.source = (Subtype.val : S → N) ⁻¹' A.chart.source
  target_eq : chart.target = (fun v : K ↦ ((0:ℝ),v)) ⁻¹' A.chart.target
  forward_readout : ∀ q : S, chart q = (A.chart (q:N)).2
  inverse_readout : ∀ v ∈ chart.target, (chart.symm v : N) = A.chart.symm (0,v)

theorem exists_nativeScalarHeightLevelSlice :
    Nonempty (NativeScalarHeightLevelSlice A) := by
  classical
  let d := A.chart
  let U : Set S := (Subtype.val : S → N) ⁻¹' d.source
  let j : K → ℝ × K := fun v ↦ (0,v)
  let W : Set K := j ⁻¹' d.target
  let P : S → K := fun q ↦ (d (q:N)).2
  let G : K → S := fun v ↦ if hv : d.symm (j v) ∈ S then ⟨d.symm (j v),hv⟩ else ⟨p,rfl⟩
  have hJ : Continuous j := continuous_const.prodMk continuous_id
  have hU : IsOpen U := d.open_source.preimage continuous_subtype_val
  have hW : IsOpen W := d.open_target.preimage hJ
  have hG (v : K) (hv : v ∈ W) : (G v : N) = d.symm (j v) := by
    have hvS : d.symm (j v) ∈ d.source := d.map_target hv
    have hQ : d.symm (j v) ∈ S := by
      apply (nativeScalarHeightLocalChart_level_iff A _ hvS).mpr
      change (d (d.symm (j v))).1 = 0
      rw [d.right_inv hv]
    simp [G,hQ]
  have hRead (q : S) (hq : q ∈ U) : d (q:N) = j (P q) :=
    Prod.ext ((nativeScalarHeightLocalChart_level_iff A q hq).mp q.property) rfl
  have hMap (q : S) (hq : q ∈ U) : P q ∈ W := by
    change j (P q) ∈ d.target
    rw [←hRead q hq]
    exact d.map_source hq
  have hC : ContinuousOn P U :=
    continuous_snd.comp_continuousOn (d.continuousOn.comp continuous_subtype_val.continuousOn (fun _ ht ↦ ht))
  have hCI : ContinuousOn G W := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (d.continuousOn_symm.comp hJ.continuousOn (fun _ ht ↦ ht)).congr hG
  let a : OpenPartialHomeomorph S K :=
    { toPartialEquiv :=
        { toFun := P
          invFun := G
          source := U
          target := W
          map_source' := fun q hq ↦ hMap q hq
          map_target' := by
            intro v hv
            change (G v : N) ∈ d.source
            rw [hG v hv]
            exact d.map_target hv
          left_inv' := by
            intro q hq
            apply Subtype.ext
            rw [hG (P q) (hMap q hq),←hRead q hq,d.left_inv hq]
          right_inv' := by
            intro v hv
            change (d (G v : N)).2 = v
            rw [hG v hv,d.right_inv hv] }
      open_source := hU
      open_target := hW
      continuousOn_toFun := hC
      continuousOn_invFun := hCI }
  refine ⟨⟨a,A.center_mem,?_,rfl,rfl,fun _ ↦ rfl,hG⟩⟩
  exact congrArg Prod.snd A.center_zero

/-- The actual inverse slice parametrization is native smooth into the
same original ambient N on its entire true open kernel target. -/
theorem nativeScalarHeightLevelSlice_parameter_contMDiffOn
    (B : NativeScalarHeightLevelSlice A) :
    ContMDiffOn 𝓘(ℝ,K) IE ∞ (fun v : K ↦ (B.chart.symm v : N)) B.chart.target := by
  let j : K →L[ℝ] ℝ × K := ContinuousLinearMap.inr ℝ ℝ K
  have hj : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ × K) ∞ j := j.contDiff.contMDiff
  have hJ : MapsTo j B.chart.target A.chart.target := by
    intro v hv
    rw [B.target_eq] at hv
    exact hv
  exact (A.inverse_smooth.comp hj.contMDiffOn hJ).congr B.inverse_readout

#print axioms nativeScalarHeightLocalChart_level_iff
#print axioms nativeScalarHeightLocalChart_level_image
#print axioms exists_nativeScalarHeightLevelSlice
#print axioms nativeScalarHeightLevelSlice_parameter_contMDiffOn
end CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
