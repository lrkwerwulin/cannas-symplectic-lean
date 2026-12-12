import CannasHarness.Chapter28ActualExponentialPhaseLog
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualExponentialPhaseLog
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel K)

def actualStockPeriodExp (v : V) (k : K) : Circle := actualPeriodPhase (fun w : V↦w k) v

omit [Fintype K] in
theorem actualStockPeriodExp_zero : actualStockPeriodExp (0:V)=(1:T) := by
  funext k
  simp [actualStockPeriodExp,actualPeriodPhase]

theorem actualStockPeriodExp_native_smooth :
    letI := standardCircleProductChartedSpace K
    ContMDiff 𝓘(ℝ,V) Iᵀ ∞ (actualStockPeriodExp (K:=K)) := by
  letI := standardCircleProductChartedSpace K
  apply standardCircleProduct_contMDiff_of_coords K 𝓘(ℝ,V)
  intro k
  have h : ContDiff ℝ ∞ (fun v : V↦(actualStockPeriodExp v k:ℂ)) :=
    contDiffOn_univ.mp (actualPeriodPhase_complex_smooth univ (fun v : V↦v k)
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : K↦ℝ) k).contDiff.contDiffOn))
  letI := finrank_real_complex_fact'
  exact h.contMDiff.codRestrict_sphere (fun v↦(actualStockPeriodExp v k).property)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (K→Circle) M]
local notation "Iᴹ" => 𝓘(ℝ,E)

def actualStockPeriodAction (p : V×M) : M := actualStockPeriodExp p.1•p.2

omit [Fintype K] [TopologicalSpace M] in
theorem actualStockPeriodAction_zero (x : M) : actualStockPeriodAction (K:=K) (0,x)=x := by
  change actualStockPeriodExp (0:V)•x=x
  rw [actualStockPeriodExp_zero,one_smul]

theorem actualStockPeriodAction_native_smooth
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun p : T×M↦p.1•p.2)) :
    ContMDiff (𝓘(ℝ,V).prod Iᴹ) Iᴹ ∞ (actualStockPeriodAction (K:=K) (M:=M)) := by
  letI := standardCircleProductChartedSpace K
  exact hAct.comp (actualStockPeriodExp_native_smooth.comp contMDiff_fst |>.prodMk contMDiff_snd)

/-- Original actual tori-action infinitesimal motion, not a supplied
generator. The coefficient is measured in period-one units. -/
def actualStockPeriodGenerator (x : M) : V→L[ℝ]E :=
  mfderiv 𝓘(ℝ,V) Iᴹ (fun v : V↦actualStockPeriodAction (v,x)) 0


/-- The original total native derivative of (v,x)↦exp(v)·x, at v=0,
is exactly the actual orbit generator plus the unchanged x-direction. -/
theorem actualStockPeriodAction_at_zero_jet
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun p : T×M↦p.1•p.2))
    (x : M) (v : V) (w : E) :
    (mfderiv (𝓘(ℝ,V).prod Iᴹ) Iᴹ (actualStockPeriodAction (K:=K)) (0,x) : (V×E)→L[ℝ]E) (v,w)=
      actualStockPeriodGenerator (K:=K) (E:=E) x v+w := by
  let A := actualStockPeriodAction (K:=K) (M:=M)
  have hA := actualStockPeriodAction_native_smooth hAct
  have hM : MDifferentiableAt (𝓘(ℝ,V).prod Iᴹ) Iᴹ A (0,x) :=
    (hA (0,x)).mdifferentiableAt (by simp)
  have hV : MDifferentiableAt 𝓘(ℝ,V) (𝓘(ℝ,V).prod Iᴹ) (fun z : V↦(z,x)) (0:V) :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hW : MDifferentiableAt Iᴹ (𝓘(ℝ,V).prod Iᴹ) (fun z : M↦((0:V),z)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  let L : (V×E)→L[ℝ]E := mfderiv (𝓘(ℝ,V).prod Iᴹ) Iᴹ A (0,x)
  have h₁ := congrArg (fun B : V→L[ℝ]E↦B v) (mfderiv_comp (0:V) hM hV)
  have h₂ := congrArg (fun B : E→L[ℝ]E↦B w) (mfderiv_comp x hM hW)
  rw [mfderiv_prod_left] at h₁
  rw [mfderiv_prod_right] at h₂
  change actualStockPeriodGenerator (K:=K) (E:=E) x v=L (v,0) at h₁
  have hEq : (A ∘ fun z : M↦((0:V),z))=id :=
    funext fun z↦actualStockPeriodAction_zero (K:=K) z
  rw [hEq,mfderiv_id] at h₂
  change w=L (0,w) at h₂
  change L (v,w)=actualStockPeriodGenerator (K:=K) (E:=E) x v+w
  calc
    L (v,w) = L (v,0)+L (0,w) := by
      rw [←map_add]
      change L (v,w)=L (v+0,0+w)
      rw [add_zero,zero_add]
    _ = _ := congrArg₂ (·+·) h₁.symm h₂.symm

/-- The literal generator of the same action is killed by the
original moment-map derivative, from invariance of that map. -/
theorem actualStockPeriodGenerator_momentDerivative_zero
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun p : T×M↦p.1•p.2))
    (μ : M→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ) (hInv : ∀a : T,∀x,μ (a•x)=μ x)
    (x : M) (v : V) :
    mfderiv Iᴹ 𝓘(ℝ,V) μ x (actualStockPeriodGenerator (K:=K) (E:=E) x v)=0 := by
  let f := fun z : V↦actualStockPeriodAction (z,x)
  have hf : ContMDiff 𝓘(ℝ,V) Iᴹ ∞ f :=
    (actualStockPeriodAction_native_smooth hAct).comp (contMDiff_id.prodMk contMDiff_const)
  have hfx : f 0=x := actualStockPeriodAction_zero (K:=K) x
  have h := mfderiv_comp_of_eq ((hμ x).mdifferentiableAt (by simp)) ((hf 0).mdifferentiableAt (by simp)) hfx
  have he : μ ∘ f=fun _ : V↦μ x :=
    funext fun z↦hInv (actualStockPeriodExp z) x
  rw [he,mfderiv_const] at h
  have hc := (congrArg (fun B : V→L[ℝ]V↦B v) h).symm
  change (mfderiv Iᴹ 𝓘(ℝ,V) μ (f 0) : E→L[ℝ]V) (actualStockPeriodGenerator (K:=K) (E:=E) x v)=0 at hc
  rwa [hfx] at hc

end CannasHarness.Chapter28ActualStockPeriodActionJet
