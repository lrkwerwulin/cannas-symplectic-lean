import CannasHarness.Chapter28ActualStockLinearFrameDisk

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.RawActualStockLinearFrameDisk
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualStockLinearFrameDisk

local notation "T" => (Unit→Circle)
local notation "D" => CircleProductModel Unit
local notation "Iᵀ" => 𝓘(ℝ,D)
local notation "Iᶜ" => 𝓘(ℝ,ℂ)
local instance rawDiskAtlas : ChartedSpace D T := standardCircleProductChartedSpace Unit

private def rawDiskAction : SmoothAction D T ℂ ℂ where
  action g z := (g ():ℂ)*z
  one z := by simp
  mul g h z := by
    change ((g ()*h ():Circle):ℂ)*z=(g ():ℂ)*((h ():ℂ)*z)
    rw [Circle.coe_mul,mul_assoc]
  smooth := by
    letI := finrank_real_complex_fact'
    have hPhase : ContMDiff Iᵀ Iᶜ ∞ (fun g:T↦(g ():ℂ)) :=
      (contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp (standardCircleProduct_eval_contMDiff Unit ())
    have hMul : ContMDiff ((Iᶜ).prod Iᶜ) Iᶜ ∞ (fun q:(Complex × Complex)↦q.1*q.2) := by
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (contDiff_fst.mul contDiff_snd).contMDiff
    exact hMul.comp ((hPhase.comp contMDiff_fst).prodMk contMDiff_snd)

private theorem rawDiskAction_fixed (g:T) : rawDiskAction.action g 0=0 := mul_zero _
def rawDiskRho (g:T) : ℂ≃L[ℝ]ℂ :=
  actualStockOriginalTangentEquiv rawDiskAction 0 rawDiskAction_fixed g

theorem rawDiskRho_formula (g:T) (v:ℂ) : rawDiskRho g v=(g ():ℂ)*v := by
  have hL : HasFDerivAt (rawDiskAction.action g) ((ContinuousLinearMap.mul ℝ ℂ) (g ():ℂ)) (0:ℂ) :=
    ((ContinuousLinearMap.mul ℝ ℂ) (g ():ℂ)).hasFDerivAt
  rw [rawDiskRho,actualStockOriginalTangentEquiv_apply]
  change (mfderiv Iᶜ Iᶜ (rawDiskAction.action g) 0) v=_
  rw [hL.hasMFDerivAt.mfderiv]
  rfl

theorem rawDiskRho_norm (g:T) (v:ℂ) : ‖rawDiskRho g v‖=‖v‖ := by
  rw [rawDiskRho_formula,norm_mul,Circle.norm_coe,one_mul]

def rawDiskScale : ℂ→L[ℝ]ℂ := (2:ℝ) • ContinuousLinearMap.id ℝ ℂ

/-- The disk can have the prescribed genuine nonidentity native
jet. The nontrivial rotation remains literal in the new disk. -/
theorem raw_actual_stock_disk_scaled_jet :
    ∃(r:ℝ)(hr:0<r)(s:actualStockFrameOpenBall ℂ r→ℂ),
      ContMDiff Iᶜ Iᶜ ∞ s ∧ Injective s ∧ s (actualStockFrameOpenBall_zero ℂ r hr)=0 ∧
      HasMFDerivAt Iᶜ Iᶜ s (actualStockFrameOpenBall_zero ℂ r hr) rawDiskScale ∧
      ∀ (g:T) (x:actualStockFrameOpenBall ℂ r),
        s (actualStockFrameOpenBall_rotate rawDiskRho rawDiskRho_norm r g x)=(g ():ℂ)*s x := by
  have hL : Injective rawDiskScale := by
    intro x y h
    change (2:ℝ)•x=(2:ℝ)•y at h
    have hh := congrArg (fun z:ℂ↦(1/2:ℝ)•z) h
    simpa only [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] using hh
  have hInt (g:T) (v:ℂ) : rawDiskScale (rawDiskRho g v)=
      actualStockOriginalTangentEquiv rawDiskAction 0 rawDiskAction_fixed g (rawDiskScale v) := by
    change (2:ℝ) • rawDiskRho g v=rawDiskRho g ((2:ℝ) • v)
    exact ((rawDiskRho g).map_smul (2:ℝ) v).symm
  obtain ⟨r,hr,s,hS,hI,h0,hJ,hA⟩ := exists_actualOriginalStockDisk_from_linearFrame
    rawDiskAction 0 rawDiskAction_fixed rawDiskRho rawDiskRho_norm rawDiskScale hL hInt
  exact ⟨r,hr,s,hS,hI,h0,hJ,hA⟩

#print axioms rawDiskRho_formula
#print axioms raw_actual_stock_disk_scaled_jet
end CannasHarness.RawActualStockLinearFrameDisk
