import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! An actual smooth scalar submersion has a genuine smooth local tangent
right inverse over an open neighborhood of any regular point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualTransverseTube

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TB" => TangentBundle IE M

/-- The true native derivative, model-valued because the target is real. -/
def actualTubeScalarDerivative (f : M→ℝ) (x : M) : E→L[ℝ]ℝ :=
  mfderiv IE IR f x

/-- Pairing the actual $df$ with any local smooth ordinary tangent section. -/
theorem actual_tube_scalar_derivative_along_smooth_section (f : M→ℝ)
    (hf : ContMDiff IE IR ∞ f) (U : Set M) (Y : (x : M)→TangentSpace IE x)
    (hY : ContMDiffOn IE (IE).tangent ∞ (fun x=>(⟨x,Y x⟩:TB)) U) :
    ContMDiffOn IE IR ∞ (fun x=>actualTubeScalarDerivative (E:=E) f x (Y x)) U := by
  have hg : ContMDiff (IE).tangent IR ∞
      (fun p : TB=>(tangentMap IE IR f p).2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ IR).comp
      (hf.contMDiff_tangentMap (m:=∞) (by simp))
  exact hg.comp_contMDiffOn hY

/-- Use an actual tangent trivialization and the reciprocal of the
nonzero scalar derivative of one smooth local frame vector. -/
theorem exists_actual_tube_local_transverse_section (f : M→ℝ)
    (hf : ContMDiff IE IR ∞ f) (p : M) (hp : Surjective (actualTubeScalarDerivative (E:=E) f p)) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ ∃ Y : (x : M)→TangentSpace IE x,
      ContMDiffOn IE (IE).tangent ∞ (fun x=>(⟨x,Y x⟩:TB)) U ∧
      ∀ x∈U,actualTubeScalarDerivative (E:=E) f x (Y x)=1 := by
  obtain ⟨v,hv⟩ := hp 1
  let e := trivializationAt E (TangentSpace IE) p
  have hpE : p∈e.baseSet := mem_baseSet_trivializationAt E (TangentSpace IE) p
  let u : E := e.continuousLinearMapAt ℝ p (show TangentSpace IE p from v)
  let X (x : M) : TangentSpace IE x := e.symmL ℝ x u
  have hXp : X p=v := e.symmL_continuousLinearMapAt (R:=ℝ) hpE (show TangentSpace IE p from v)
  have hX : ContMDiffOn IE (IE).tangent ∞ (fun x=>(⟨x,X x⟩:TB)) e.baseSet := by
    apply (e.contMDiffOn_section_baseSet_iff (IB:=IE) (n:=∞)).mpr
    refine (contMDiffOn_const (c:=u)).congr ?_
    intro x hx
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx,e.continuousLinearMapAt_symmL (R:=ℝ) hx]
  let g (x : M) := actualTubeScalarDerivative (E:=E) f x (X x)
  have hg : ContMDiffOn IE IR ∞ g e.baseSet :=
    actual_tube_scalar_derivative_along_smooth_section f hf _ X hX
  have hgp : g p=1 := by change actualTubeScalarDerivative (E:=E) f p (X p)=1; rw [hXp,hv]
  let U := e.baseSet ∩ g ⁻¹' ({(0:ℝ)}ᶜ)
  have hU : IsOpen U := hg.continuousOn.isOpen_inter_preimage e.open_baseSet
    isClosed_singleton.isOpen_compl
  have hpU : p∈U := ⟨hpE,show g p≠0 from hgp.trans_ne one_ne_zero⟩
  let Y (x : M) : TangentSpace IE x := (g x)⁻¹ • X x
  have hu : ∀ x∈U,g x≠0 := fun _ hx=>hx.2
  have hg' : ContMDiffOn IE IR ∞ (fun x=>(g x)⁻¹) U :=
    (hg.mono inter_subset_left).inv₀ hu
  refine ⟨U,hU,hpU,Y,hg'.smul_section (hX.mono inter_subset_left),?_⟩
  intro x hx
  change actualTubeScalarDerivative (E:=E) f x ((g x)⁻¹ • X x)=1
  rw [map_smul]
  change (g x)⁻¹ * g x=1
  exact inv_mul_cancel₀ (hu x hx)

/-- This proves openness from local native right inverses, not from
assuming the inverse image of a whole band of regular values. -/
theorem actual_tube_scalar_regular_open (f : M→ℝ) (hf : ContMDiff IE IR ∞ f) :
    IsOpen {x | Surjective (actualTubeScalarDerivative (E:=E) f x)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨U,hU,hpU,Y,_hY,hD⟩ := exists_actual_tube_local_transverse_section f hf p hp
  apply Filter.mem_of_superset (hU.mem_nhds hpU)
  intro q hq a
  refine ⟨a • Y q,?_⟩
  rw [map_smul,hD q hq,smul_eq_mul,mul_one]

#print axioms actual_tube_scalar_derivative_along_smooth_section
#print axioms exists_actual_tube_local_transverse_section
#print axioms actual_tube_scalar_regular_open
end CannasHarness.Smooth.Ch30ActualTransverseTube
