import CannasHarness.Chapter28ActualTwoSquaredRadiusPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff
namespace CannasHarness.Chapter28ActualSecondSquaredRadiusPhase
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor
open CannasHarness.Chapter28ActualTwoSquaredRadiusPhase

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "X" => TwoComplexParameters P
local notation "Y" => TwoSquareParameters P

def actualTwoComplexSwap (x:X) : X := ((x.1.1,x.2),x.1.2)

def actualTwoSquareSwap : Y→L[ℝ]Y :=
  let A := (ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ (P×ℝ) ℝ)
  let T := ContinuousLinearMap.snd ℝ (P×ℝ) ℝ
  let U := (ContinuousLinearMap.snd ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ (P×ℝ) ℝ)
  (A.prod T).prod U

def actualSecondSquaredPhase (C:Set P) (r₁ r₂:ℝ) (f:X→Complex) : Y→Complex :=
  actualTwoSquaredPhase C r₂ r₁ (f∘actualTwoComplexSwap) ∘ actualTwoSquareSwap

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem actualTwoComplexSwap_mapsTo (C:Set P) (r₁ r₂:ℝ) :
    MapsTo actualTwoComplexSwap (twoComplexRadiusBox C r₁ r₂) (twoComplexRadiusBox C r₂ r₁) :=
  fun _ hx↦⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩

theorem actualTwoSquareSwap_mapsTo (C:Set P) (r₁ r₂:ℝ) :
    MapsTo actualTwoSquareSwap (twoSquaredRadiusBox C r₁ r₂) (twoSquaredRadiusBox C r₂ r₁) :=
  fun _ hx↦⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩

/-- The other actual component also has a joint phase on the
same original pair of squared radii, with exactly the square
coordinate swap in its full within-derivative. -/
theorem actualSecondSquaredPhase_spec (C:Set P) (r₁ r₂:ℝ) (hr₁:0<r₁) (hr₂:0<r₂)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:X→Complex) (hf:ContDiffOn ℝ ∞ f (twoComplexRadiusBox C r₁ r₂))
    (hEq:∀(a:Circle)(x:X),x∈twoComplexRadiusBox C r₁ r₂→
      f (actualTwoSecondRotation a x)=(a:Complex)*f x)
    (hInv:∀(a:Circle)(x:X),x∈twoComplexRadiusBox C r₁ r₂→f (actualTwoFirstRotation a x)=f x)
    (hNorm:∀x∈twoComplexRadiusBox C r₁ r₂,‖f x‖=‖x.1.2‖) :
    ContDiffOn ℝ ∞ (actualSecondSquaredPhase C r₁ r₂ f) (twoSquaredRadiusBox C r₁ r₂) ∧
    (∀x∈twoSquaredRadiusBox C r₁ r₂,HasFDerivWithinAt (actualSecondSquaredPhase C r₁ r₂ f)
      ((actualEvenSquareLiftJet (squaredRadiusBox C r₂) r₁
        (actualTwoSignedPhase C r₂ r₁ (f∘actualTwoComplexSwap))
        (actualSquareRootRead (actualTwoSquareSwap x))).comp actualTwoSquareSwap)
      (twoSquaredRadiusBox C r₁ r₂) x) ∧
    (∀x∈twoSquaredRadiusBox C r₁ r₂,‖actualSecondSquaredPhase C r₁ r₂ f x‖=1) ∧
    ∀x∈twoComplexRadiusBox C r₁ r₂,f x=x.1.2*actualSecondSquaredPhase C r₁ r₂ f (actualTwoSquaredRead x) := by
  let g : X→Complex := f∘actualTwoComplexSwap
  have hs : ContDiff ℝ ∞ (actualTwoComplexSwap (P:=P)) := by
    unfold actualTwoComplexSwap
    fun_prop
  have hg : ContDiffOn ℝ ∞ g (twoComplexRadiusBox C r₂ r₁) :=
    hf.comp hs.contDiffOn (actualTwoComplexSwap_mapsTo C r₂ r₁)
  have hgEq : ActualCircleRotationEquivariantOn g (twoComplexRadiusBox C r₂ r₁) :=
    fun a x hx↦hEq a (actualTwoComplexSwap x) (actualTwoComplexSwap_mapsTo C r₂ r₁ hx)
  have hgInv (a:Circle) (x:X) (hx:x∈twoComplexRadiusBox C r₂ r₁) :
      g (actualTwoSecondRotation a x)=g x :=
    hInv a (actualTwoComplexSwap x) (actualTwoComplexSwap_mapsTo C r₂ r₁ hx)
  have hgNorm (x:X) (hx:x∈twoComplexRadiusBox C r₂ r₁) : ‖g x‖=‖x.2‖ :=
    hNorm (actualTwoComplexSwap x) (actualTwoComplexSwap_mapsTo C r₂ r₁ hx)
  obtain ⟨hG,hD⟩ :=
    actualTwoSquaredPhase_smooth_with_jet C r₂ r₁ hr₂ hr₁ hCl hCv hInt g hg hgEq hgInv
  let S : Y→L[ℝ]Y := actualTwoSquareSwap
  have hM : MapsTo S (twoSquaredRadiusBox C r₁ r₂) (twoSquaredRadiusBox C r₂ r₁) :=
    actualTwoSquareSwap_mapsTo C r₁ r₂
  have hSC : ContDiffOn ℝ ∞ (S:Y→Y) (twoSquaredRadiusBox C r₁ r₂) := S.contDiff.contDiffOn
  refine ⟨hG.comp hSC hM,?_,?_,?_⟩
  · intro x hx
    have hSD : HasFDerivWithinAt (S:Y→Y) S (twoSquaredRadiusBox C r₁ r₂) x :=
      S.hasFDerivAt.hasFDerivWithinAt
    exact (hD (S x) (hM hx)).comp x hSD hM
  · intro x hx
    exact actualTwoSquaredPhase_unit C r₂ r₁ hr₂ hr₁ hCl hCv hInt g hg hgEq hgNorm _ (hM hx)
  · intro x hx
    exact actualTwoSquaredPhase_factor C r₂ r₁ hr₂ hr₁ hCl hCv hInt g hg hgEq hgInv
      (actualTwoComplexSwap x) (actualTwoComplexSwap_mapsTo C r₁ r₂ hx)

#print axioms actualSecondSquaredPhase_spec
end CannasHarness.Chapter28ActualSecondSquaredRadiusPhase
