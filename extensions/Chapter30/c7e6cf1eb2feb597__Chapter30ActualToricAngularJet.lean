import CannasHarness.Chapter30ActualMarkedTorusUnitHaar

/-! The original toric angle is the actual parameter of `Circle.exp`,
not the unit lattice period parameter. This fixes the native
differential, including its sign, in arbitrary finite rank. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ToricAngular
open Ch30ActualPhaseHaar
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold

def actualToricBookAngleScale : ℝ := 2*Real.pi

theorem actual_toric_book_angle_scale_pos : 0<actualToricBookAngleScale :=
  mul_pos (by norm_num) Real.pi_pos

variable {I : Type} [Fintype I]
local notation "V" => (I→ℝ)
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "IV" => 𝓘(ℝ,V)
local notation "IG" => 𝓘(ℝ,D)
local notation "κ" => actualToricBookAngleScale
local instance actualAngularStockAtlas : ChartedSpace D G := standardCircleProductChartedSpace I

/-- The originally marked coordinate angles on the literal torus. -/
def actualToricAngularExp : V→G :=
  actualStockPeriodExp ∘ (fun x : V=>κ⁻¹ • x)

omit [Fintype I] in
theorem actual_toric_angular_exp_apply (x : V) (i : I) :
    actualToricAngularExp x i=Circle.exp (x i) := by
  change Circle.exp (κ*(κ⁻¹*x i))=Circle.exp (x i)
  rw [←mul_assoc,mul_inv_cancel₀ actual_toric_book_angle_scale_pos.ne',one_mul]

theorem actual_toric_angular_exp_smooth :
    ContMDiff IV IG ∞ (actualToricAngularExp (I:=I)) := by
  have h : ContDiff ℝ ∞ (fun x : V=>κ⁻¹ • x) :=
    (κ⁻¹ • ContinuousLinearMap.id ℝ V).contDiff
  exact (actualStockPeriodExp_native_smooth (K:=I)).comp h.contMDiff

def actualToricAngularExpJet : V→L[ℝ]D :=
  mfderiv IV IG (actualToricAngularExp (I:=I)) (0:V)

theorem actual_toric_angular_exp_hasMFDerivAt :
    HasMFDerivAt IV IG (actualToricAngularExp (I:=I)) 0
      (κ⁻¹ • actualStockPeriodExponentialJet (K:=I)) := by
  let L : V→L[ℝ]V := κ⁻¹ • ContinuousLinearMap.id ℝ V
  have ha : HasMFDerivAt IV IV (fun x : V=>κ⁻¹ • x) 0 L := L.hasFDerivAt.hasMFDerivAt
  have he := (actualStockPeriodExp_native_smooth (K:=I)).mdifferentiableAt (x:=(0:V)) (by simp)
  have hd : HasMFDerivAt IV IG (actualStockPeriodExp (K:=I)) (κ⁻¹ • (0:V))
      (actualStockPeriodExponentialJet (K:=I)) := by
    rw [smul_zero]
    exact he.hasMFDerivAt
  have h := hd.comp (0:V) ha
  have hj : (actualStockPeriodExponentialJet (K:=I)).comp L =
      κ⁻¹ • actualStockPeriodExponentialJet (K:=I) := by
    apply ContinuousLinearMap.ext
    intro x
    change actualStockPeriodExponentialJet (κ⁻¹ • x)=κ⁻¹ • actualStockPeriodExponentialJet x
    exact map_smul _ _ _
  rw [hj] at h
  exact h

theorem actual_toric_angular_jet_eq :
    actualToricAngularExpJet (I:=I)=κ⁻¹ • actualStockPeriodExponentialJet (K:=I) :=
  (actual_toric_angular_exp_hasMFDerivAt (I:=I)).mfderiv

/-- Check the actual jet against the smooth original inclusion
of the stock torus into the complex product: a positive angle
has ambient derivative +i, not 2πi or −i. -/
theorem actual_toric_angular_jet_complex (x : V) :
    (mfderiv IG 𝓘(ℝ,I→ℂ) (fun g : G=>fun i=>(g i:ℂ)) (1:G) : D→L[ℝ](I→ℂ))
      (actualToricAngularExpJet x) = fun i=>(x i : ℂ)*Complex.I := by
  have h : actualToricAngularExpJet x=actualStockPeriodExponentialJet (κ⁻¹ • x) := by
    rw [actual_toric_angular_jet_eq]
    exact (map_smul (actualStockPeriodExponentialJet (K:=I)) κ⁻¹ x).symm
  rw [h,actualStockPeriodExponentialJet_complex]
  funext i
  change ((κ*(κ⁻¹*x i) : ℝ):ℂ)*Complex.I=(x i:ℂ)*Complex.I
  rw [←mul_assoc, mul_inv_cancel₀ actual_toric_book_angle_scale_pos.ne',one_mul]

variable [DecidableEq I]
def actualToricAngularDirection (i : I) : D :=
  actualToricAngularExpJet (Pi.single i 1)

theorem actual_toric_angular_direction_eq (i : I) :
    actualToricAngularDirection i=κ⁻¹ • actualStockMarkedPhaseBasis i := by
  rw [actualToricAngularDirection,actual_toric_angular_jet_eq]
  change κ⁻¹ • actualStockPeriodExponentialJet (Pi.single i 1)=_ 
  rw [actualStockMarkedPhaseBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  rfl

#print axioms actual_toric_book_angle_scale_pos
#print axioms actual_toric_angular_exp_apply
#print axioms actual_toric_angular_exp_smooth
#print axioms actual_toric_angular_exp_hasMFDerivAt
#print axioms actual_toric_angular_jet_eq
#print axioms actual_toric_angular_jet_complex
#print axioms actual_toric_angular_direction_eq
end CannasHarness.Smooth.Ch30ToricAngular
