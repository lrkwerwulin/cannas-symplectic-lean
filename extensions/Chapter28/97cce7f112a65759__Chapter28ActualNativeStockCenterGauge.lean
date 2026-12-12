import CannasHarness.Chapter28ActualStockPeriodExponentialJet
import CannasHarness.Chapter27NativeLieIdentityDerivative

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Function Set
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeStockCenterGauge
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Smooth.Ch27IntegerSubtorus

variable {K B S : Type} [Fintype K]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "U" => (K→ℝ)
local instance stockCharts : ChartedSpace D T := standardCircleProductChartedSpace K
local instance stockLie : LieGroup 𝓘(ℝ,D) ∞ T := standardCircleProductLieGroup K
local notation "Iₜ" => 𝓘(ℝ,D)
local notation "Iᵤ" => 𝓘(ℝ,U)
local notation "Iᵦ" => 𝓘(ℝ,B)
local notation "J" => actualStockPeriodExponentialJet (K:=K)
local notation "E" => actualStockPeriodExp (K:=K)

/-- The actual inverse of the stock period-exponential derivative.
The true derivative, not the raw real coordinates, fixes the scale. -/
def actualStockCenterJetInverse : D→L[ℝ]U :=
  (LinearEquiv.ofBijective (J).toLinearMap
    (actualStockPeriodExponentialJet_bijective (K:=K))).symm.toLinearMap.toContinuousLinearMap

theorem actualStockCenterJetInverse_cancel (v:D) :
    J (actualStockCenterJetInverse v)=v := by
  let A := LinearEquiv.ofBijective (J).toLinearMap
    (actualStockPeriodExponentialJet_bijective (K:=K))
  exact A.apply_symm_apply v

/-- Actual native stock torus phases with an arbitrary prescribed
continuous-linear derivative, using the period-one exponential. -/
def actualStockCenterGaugeAngle (a:B→L[ℝ]D) (b:B) : T :=
  E (actualStockCenterJetInverse (a b))

theorem actualStockCenterGaugeAngle_zero (a:B→L[ℝ]D) :
    actualStockCenterGaugeAngle a 0=1 := by
  unfold actualStockCenterGaugeAngle
  rw [map_zero,map_zero,actualStockPeriodExp_zero]

theorem actualStockCenterGaugeAngle_smooth (a:B→L[ℝ]D) :
    ContMDiff Iᵦ Iₜ ∞ (actualStockCenterGaugeAngle a) :=
  actualStockPeriodExp_native_smooth.comp (actualStockCenterJetInverse.comp a).contDiff.contMDiff

theorem actualStockCenterGaugeAngle_hasMFDerivAt (a:B→L[ℝ]D) :
    HasMFDerivAt Iᵦ Iₜ (actualStockCenterGaugeAngle a) 0 a := by
  let A := actualStockCenterJetInverse.comp a
  have h₀ : A 0=0 := map_zero _
  have hE : HasMFDerivAt Iᵤ Iₜ E (A 0) J := h₀.symm ▸
    (actualStockPeriodExp_native_smooth.mdifferentiableAt (x:=(0:U)) (by simp)).hasMFDerivAt
  have h : HasMFDerivAt Iᵦ Iₜ (E ∘ (A:B→U)) 0 ((J).comp A) :=
    hE.comp (0:B) A.hasFDerivAt.hasMFDerivAt
  have hc : (J).comp A=a := by
    apply ContinuousLinearMap.ext
    intro x
    change J (actualStockCenterJetInverse (a x))=a x
    exact actualStockCenterJetInverse_cancel (a x)
  exact @Eq.ndrec (B→L[ℝ]D) ((J).comp A)
    (fun L:B→L[ℝ]D↦HasMFDerivAt Iᵦ Iₜ (actualStockCenterGaugeAngle a) 0 L)
    h a hc

local notation "X" => (T×(B×S))
local notation "V" => (D×(B×S))
local notation "Iᶠ" => 𝓘(ℝ,B×S)
local notation "Iₓ" => 𝓘(ℝ,V)
local instance stockProductChart : ChartedSpace V X := prodChartedSpace D T (B×S) (B×S)

/-- Exact global angular correction preserving the original
base/slice and having explicit inverse. This is a genuine native
map of the same stock torus times its real/complex fiber. -/
def actualNativeStockCenterGauge (a:B→L[ℝ]D) : Diffeomorph Iₓ Iₓ X X ∞ := by
  let s := actualStockCenterGaugeAngle a
  let π := ContinuousLinearMap.fst ℝ B S
  have hs : ContMDiff ((Iₜ).prod Iᶠ) Iₜ ∞ (fun z:X↦s z.2.1) :=
    (actualStockCenterGaugeAngle_smooth a).comp (π.contDiff.contMDiff.comp contMDiff_snd)
  refine ⟨⟨fun z↦(z.1*s z.2.1,z.2),fun z↦(z.1*(s z.2.1)⁻¹,z.2),?_,?_⟩,?_,?_⟩
  · intro z
    exact Prod.ext (mul_inv_cancel_right z.1 (s z.2.1)) rfl
  · intro z
    exact Prod.ext (inv_mul_cancel_right z.1 (s z.2.1)) rfl
  · rw [modelWithCornersSelf_prod]
    exact (contMDiff_fst.mul hs).prodMk contMDiff_snd
  · rw [modelWithCornersSelf_prod]
    exact (contMDiff_fst.mul hs.inv).prodMk contMDiff_snd

theorem actualNativeStockCenterGauge_center (a:B→L[ℝ]D) (t:T) :
    actualNativeStockCenterGauge (S:=S) a (t,0,0)=(t,0,0) := by
  refine Prod.ext ?_ rfl
  change t*actualStockCenterGaugeAngle a 0=t
  rw [actualStockCenterGaugeAngle_zero,mul_one]

theorem actualNativeStockCenterGauge_commutes (a:B→L[ℝ]D) (g:T) (φ:S→S) (p:X) :
    actualNativeStockCenterGauge a (g*p.1,p.2.1,φ p.2.2)=
      (g*(actualNativeStockCenterGauge a p).1,
        (actualNativeStockCenterGauge a p).2.1,φ (actualNativeStockCenterGauge a p).2.2) := by
  exact Prod.ext (mul_assoc g p.1 (actualStockCenterGaugeAngle a p.2.1)) rfl

/-- Both free and slice coordinate moment values are unchanged by
the gauge, including every function of these actual coordinates. -/
theorem actualNativeStockCenterGauge_base_map (a:B→L[ℝ]D) {W:Type} (m:B×S→W) (p:X) :
    m (actualNativeStockCenterGauge a p).2=m p.2 := rfl

/-- The actual gauge does not shrink any genuinely angular-invariant
chart source (or target); multiplication on the right by its variable
phase is a left translation in the same commutative stock torus. -/
theorem actualNativeStockCenterGauge_mem_iff
    (a:B→L[ℝ]D) (Cset:Set X) (hU:∀ g:T,∀p:X,p∈Cset→(g*p.1,p.2)∈Cset) (p:X) :
    actualNativeStockCenterGauge a p∈Cset ↔ p∈Cset := by
  let β := actualStockCenterGaugeAngle a p.2.1
  have he : actualNativeStockCenterGauge a p=(β*p.1,p.2) :=
    Prod.ext (mul_comm p.1 β) rfl
  constructor
  · intro hp
    have hc := hU β⁻¹ (actualNativeStockCenterGauge a p) hp
    rw [he] at hc
    have hh : (β⁻¹*(β*p.1),p.2)=p := Prod.ext (inv_mul_cancel_left β p.1) rfl
    exact hh ▸ hc
  · intro hp
    rw [he]
    exact hU β p hp

/-- Exact entire native derivative at the center. The genuine
prescribed algebraic shear is now integrated, with the original
period convention and no substituted graph. -/
theorem actualNativeStockCenterGauge_derivative (a:B→L[ℝ]D) (v:V) :
    (mfderiv Iₓ Iₓ (actualNativeStockCenterGauge (S:=S) a : X→X) (1,0,0) : V→L[ℝ]V) v=
      (v.1+a v.2.1,v.2) := by
  let p : X := (1,0,0)
  let s := actualStockCenterGaugeAngle a
  let F : X→T := Prod.fst
  let R : X→B×S := Prod.snd
  let H : X→T := fun x↦s x.2.1
  let f := ContinuousLinearMap.fst ℝ D (B×S)
  let r := ContinuousLinearMap.snd ℝ D (B×S)
  let u := ContinuousLinearMap.fst ℝ B S
  have hF : HasMFDerivAt Iₓ Iₜ F p f := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_fst (I:=Iₜ) (I':=Iᶠ) (x:=p)
  have hR : HasMFDerivAt Iₓ Iᶠ R p r := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_snd (I:=Iₜ) (I':=Iᶠ) (x:=p)
  have hU : HasMFDerivAt Iᶠ Iᵦ (Prod.fst:B×S→B) (R p) u :=
    u.hasFDerivAt.hasMFDerivAt
  have hs : HasMFDerivAt Iᵦ Iₜ s ((Prod.fst:B×S→B) (R p)) a :=
    actualStockCenterGaugeAngle_hasMFDerivAt a
  have hH : HasMFDerivAt Iₓ Iₜ H p (a.comp (u.comp r)) := by
    have h := hs.comp p (hU.comp p hR)
    exact h
  have hFs : ContMDiff Iₓ Iₜ ∞ F := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hRs : ContMDiff Iₓ Iᶠ ∞ R := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hHs : ContMDiff Iₓ Iₜ ∞ H :=
    (actualStockCenterGaugeAngle_smooth a).comp (u.contDiff.contMDiff.comp hRs)
  have hJ : (mfderiv Iₓ Iₜ (fun x:X↦F x*H x) p : V→L[ℝ]D)=f+a.comp (u.comp r) := by
    have h := actual_product_derivative_at_unit F H hFs hHs p rfl (actualStockCenterGaugeAngle_zero a)
    rwa [hF.mfderiv,hH.mfderiv] at h
  have hh := mfderiv_prodMk ((hFs.mul hHs).mdifferentiableAt (x:=p) (by simp)) hR.mdifferentiableAt
  rw [←modelWithCornersSelf_prod] at hh
  change (mfderiv Iₓ Iₓ (actualNativeStockCenterGauge (S:=S) a:X→X) p : V→L[ℝ]V)=
    (mfderiv Iₓ Iₜ (fun x:X↦F x*H x) p).prod (mfderiv Iₓ Iᶠ R p) at hh
  rw [hJ,hR.mfderiv] at hh
  have hv := congrArg (fun A:V→L[ℝ]V↦A v) hh
  exact hv

end CannasHarness.Chapter28ActualNativeStockCenterGauge

