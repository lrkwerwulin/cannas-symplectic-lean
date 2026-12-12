import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeProductDerivative
variable {E F V M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IV" => 𝓘(ℝ,V)

/-- A true joint derivative is determined by its two slice derivatives.
No independently supplied joint differential is used. -/
theorem hasMFDerivAt_of_slices (G : N×V→M) (p : N) (v : V)
    (hG : MDifferentiableAt ((IF).prod IV) IE G (p,v))
    (L : F→L[ℝ]E) (B : V→L[ℝ]E)
    (hbase : HasMFDerivAt IF IE (fun q=>G (q,v)) p L)
    (hfiber : HasMFDerivAt IV IE (fun w=>G (p,w)) v B) :
    HasMFDerivAt ((IF).prod IV) IE G (p,v) (L.coprod B) := by
  let D : (F×V)→L[ℝ]E := mfderiv ((IF).prod IV) IE G (p,v)
  have hl : D.comp (ContinuousLinearMap.inl ℝ F V)=L := by
    have h := hG.hasMFDerivAt.comp p
      ((hasMFDerivAt_id p).prodMk (hasMFDerivAt_const v p))
    exact hasMFDerivAt_unique h hbase
  have hr : D.comp (ContinuousLinearMap.inr ℝ F V)=B := by
    have h := hG.hasMFDerivAt.comp v
      ((hasMFDerivAt_const p v).prodMk (hasMFDerivAt_id v))
    exact hasMFDerivAt_unique h hfiber
  have he : D=L.coprod B := by
    apply ContinuousLinearMap.ext
    intro z
    have hzl := congrArg (fun A : F→L[ℝ]E=>A z.1) hl
    have hzr := congrArg (fun A : V→L[ℝ]E=>A z.2) hr
    change D (z.1,0)=L z.1 at hzl
    change D (0,z.2)=B z.2 at hzr
    change D z=L z.1+B z.2
    calc
      D z = D ((z.1,0)+(0,z.2)) := by rw [Prod.mk_add_mk,add_zero,zero_add]
      _ = D (z.1,0)+D (0,z.2) := D.map_add _ _
      _ = L z.1+B z.2 := by rw [hzl,hzr]
  exact hG.hasMFDerivAt.congr_mfderiv he

#print axioms hasMFDerivAt_of_slices
end CannasHarness.Smooth.Ch09NativeProductDerivative
