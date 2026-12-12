import CannasHarness.CodexAIGCReduction
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24NoetherCounterexample

abbrev ZeroModel := Fin 0 → ℝ
def Two := Multiplicative (ZMod 2)
instance : CommGroup Two := inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))
instance : Fintype Two := inferInstanceAs (Fintype (Multiplicative (ZMod 2)))
instance : DecidableEq Two := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))
instance : TopologicalSpace Two := ⊥
instance : DiscreteTopology Two := ⟨rfl⟩
instance : CompactSpace Two := by infer_instance
instance : T2Space Two := by infer_instance

def flip : Two := Multiplicative.ofAdd (1 : ZMod 2)
theorem flip_ne_one : flip ≠ 1 := by decide
theorem flip_mul_flip : flip * flip = 1 := by decide
theorem two_cases (g : Two) : g = 1 ∨ g = flip := by
  exact (by decide : ∀ h : Two, h = 1 ∨ h = flip) g

/-- Actual singleton coordinate chart of the finite discrete group, with
its ORIGINAL discrete topology and true zero-dimensional real model. -/
def discreteChart (g : Two) : OpenPartialHomeomorph Two ZeroModel where
  toFun _ := 0
  invFun _ := g
  source := {g}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_singleton g
  left_inv' _ hx := (mem_singleton_iff.mp hx).symm
  right_inv' _ _ := Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuous_const.continuousOn
  continuousOn_invFun := continuous_const.continuousOn

instance : ChartedSpace ZeroModel Two where
  atlas := range discreteChart
  chartAt := discreteChart
  mem_chart_source g := mem_singleton g
  chart_mem_atlas g := mem_range_self g

instance : IsManifold 𝓘(ℝ,ZeroModel) ∞ Two := by
  apply isManifold_of_contDiffOn
  intro _u _v _hu _hv
  exact (contDiffOn_const (c := (0 : ZeroModel))).congr (fun _ _ => Subsingleton.elim _ _)

instance : LieGroup 𝓘(ℝ,ZeroModel) ∞ Two where
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

/-- The ACTUAL finite Lie-group left action on its actual discrete native
zero-dimensional manifold. -/
def regularAction : SmoothAction ZeroModel Two ZeroModel Two where
  action g p := g*p
  one p := one_mul p
  mul g h p := mul_assoc g h p
  smooth := contMDiff_of_discreteTopology

/-- Smooth but genuinely NOT invariant under the actual finite group. -/
def observable (g : Two) : ℝ := if g = 1 then 0 else 1

theorem observable_smooth : ContMDiff 𝓘(ℝ,ZeroModel) 𝓘(ℝ,ℝ) ∞ observable :=
  contMDiff_of_discreteTopology

theorem observable_not_invariant : ¬ regularAction.IsIntegralOfMotion observable := by
  intro h
  have hh := h flip 1
  have hflip : observable flip = 1 := if_neg flip_ne_one
  have hone : observable 1 = 0 := if_pos rfl
  change observable (flip*1) = observable 1 at hh
  rw [mul_one,hflip,hone] at hh
  exact one_ne_zero hh

#print axioms flip_ne_one
#print axioms flip_mul_flip
#print axioms two_cases
#print axioms discreteChart
#print axioms regularAction
#print axioms observable_smooth
#print axioms observable_not_invariant
end CannasHarness.Smooth.Ch24NoetherCounterexample
