import CannasHarness.Chapter18ActualJointLevelMaximalHamiltonianFlow
import Mathlib.Tactic.FinCases

/-! The exact cotangent-coordinate manifold for the single-start
completeness audit. Delete the configuration (1,1), at every momentum.
All charts are the actual ambient open-subtype charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18SingleStartPunctured

abbrev Config := Fin 2 → ℝ
abbrev Phase := Config × Config
abbrev Index := Fin 2
def deletedConfig : Config := fun _ => 1
def puncturedPhase : Opens Phase :=
  ⟨{x | x.1 ≠ deletedConfig},
    (isClosed_singleton : IsClosed ({deletedConfig} : Set Config)).isOpen_compl.preimage continuous_fst⟩

local notation "Patch" => puncturedPhase
local notation "IP" => 𝓘(ℝ,Phase)
local notation "IQ" => 𝓘(ℝ,Config)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem undeleted_origin : (0:Config) ≠ deletedConfig := by
  intro h
  have h' := congrFun h (0:Index)
  change (0:ℝ)=1 at h'
  exact zero_ne_one h'

def initialPoint : Patch := ⟨(0,0),undeleted_origin⟩
def unitConfig (i : Index) : Config := Pi.single i 1
def horizontal (i : Index) : Phase := (unitConfig i,0)
def vertical (i : Index) : Phase := (0,unitConfig i)

theorem unitConfig_same (i : Index) : unitConfig i i = 1 := by simp [unitConfig]

theorem unitConfig_other {i j : Index} (h : j ≠ i) : unitConfig i j = 0 := by
  simp only [unitConfig,Pi.single_eq_of_ne h]

theorem punctured_chartAt (p : Patch) :
    chartAt Phase p = puncturedPhase.openPartialHomeomorphSubtypeCoe ⟨p⟩ := by
  rw [Opens.chartAt_eq,chartAt_self_eq,OpenPartialHomeomorph.subtypeRestr_def,
    OpenPartialHomeomorph.trans_refl]

theorem punctured_chartAt_apply (p x : Patch) : chartAt Phase p x = x.val := by
  rw [punctured_chartAt]
  rfl

theorem punctured_chartAt_source (p : Patch) : (chartAt Phase p).source = univ := by
  rw [punctured_chartAt,Opens.openPartialHomeomorphSubtypeCoe_source]

theorem punctured_chartAt_target (p : Patch) : (chartAt Phase p).target = (Patch : Set Phase) := by
  rw [punctured_chartAt,Opens.openPartialHomeomorphSubtypeCoe_target]

/-- The derivative uses the actual inclusion of this exact open subset. -/
theorem punctured_inclusion_mfderiv (p : Patch) :
    mfderiv IP IP (Subtype.val : Patch → Phase) p = ContinuousLinearMap.id ℝ Phase := by
  have hm : MDifferentiableAt IP IP (Subtype.val : Patch → Phase) p :=
    (contMDiff_subtype_val (I := IP) (U := Patch) (n := ∞)).mdifferentiableAt (by simp)
  let c := chartAt Phase p
  have h₁ : (extChartAt IP p) p = p.val := by
    rw [extChartAt_coe,Function.comp_apply,punctured_chartAt_apply]
    rfl
  have hEq : writtenInExtChartAt IP IP p (Subtype.val : Patch → Phase) =ᶠ[𝓝 p.val] id := by
    filter_upwards [puncturedPhase.isOpen.mem_nhds p.property] with y hy
    have ht : y ∈ c.target := by rwa [punctured_chartAt_target]
    have h : (c.symm y).val = y := by
      rw [←punctured_chartAt_apply p (c.symm y)]
      exact c.right_inv ht
    simpa only [writtenInExtChartAt,Function.comp_apply,extChartAt_coe,extChartAt_coe_symm,
      chartAt_self_eq,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      OpenPartialHomeomorph.refl_apply,id_eq] using h
  have hR : range (IP : Phase → Phase) = univ := by simp
  simp only [mfderiv,hm,if_pos,hR,fderivWithin_univ,h₁]
  rw [hEq.fderiv_eq,fderiv_id]

theorem punctured_chart_inverse_mfderiv (p : Patch) {x : Phase} (hx : x ∈ (chartAt Phase p).target) :
    mfderiv IP IP (chartAt Phase p).symm x = ContinuousLinearMap.id ℝ Phase := by
  let c := chartAt Phase p
  let d : Phase → Patch := c.symm
  let g : Patch → Phase := Subtype.val
  have hd : ContMDiffAt IP IP ∞ d x :=
    (contMDiffOn_chart_symm (I := IP) (n := ∞) (x := p)).contMDiffAt (c.open_target.mem_nhds hx)
  have hg : ContMDiff IP IP ∞ g := contMDiff_subtype_val
  have he : g ∘ d =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_target.mem_nhds hx] with y hy
    change (c.symm y).val = y
    rw [←punctured_chartAt_apply p (c.symm y)]
    exact c.right_inv hy
  have hc := mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
  change (mfderiv IP IP (g ∘ d) x : Phase →L[ℝ] Phase) =
    (mfderiv IP IP g (d x)).comp (mfderiv IP IP d x) at hc
  rw [he.mfderiv_eq,mfderiv_id,show mfderiv IP IP g (d x) =
    ContinuousLinearMap.id ℝ Phase from punctured_inclusion_mfderiv (d x)] at hc
  apply ContinuousLinearMap.ext
  intro v
  have hh := congrArg (fun L : Phase →L[ℝ] Phase => L v) hc
  change v = mfderiv IP IP d x v at hh
  exact hh.symm

/-- Literal constant fields are smooth in the stock native tangent bundle.
This uses the actual derivative of the native flat chart, not an assumed trivialization. -/
theorem punctured_constant_field_smooth (v : Phase) :
    ContMDiff IP (ModelWithCorners.tangent IP) ∞ (fun p : Patch => (⟨p,v⟩ : TangentBundle IP Patch)) := by
  intro p
  rw [Bundle.contMDiffAt_section]
  have h : (fun z : Patch => (trivializationAt Phase (TangentSpace IP) p
      (⟨z,v⟩ : TangentBundle IP Patch)).2) = fun _ : Patch => v := by
    funext z
    have hz : z ∈ (chartAt Phase p).source := by
      rw [punctured_chartAt_source]
      trivial
    have hZ : z ∈ (trivializationAt Phase (TangentSpace IP) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hz
    rw [←(trivializationAt Phase (TangentSpace IP) p).continuousLinearMapAt_apply_of_mem (R := ℝ) hZ,
      TangentBundle.continuousLinearMapAt_trivializationAt hz]
    have he : (extChartAt IP p : Patch → Phase) = Subtype.val := by
      funext x
      rw [extChartAt_coe,Function.comp_apply,punctured_chartAt_apply]
      rfl
    rw [he,punctured_inclusion_mfderiv]
    rfl
  rw [h]
  exact contMDiffAt_const

#print axioms punctured_chartAt
#print axioms punctured_inclusion_mfderiv
#print axioms punctured_chart_inverse_mfderiv
#print axioms punctured_constant_field_smooth
end CannasHarness.Smooth.Ch18SingleStartPunctured
