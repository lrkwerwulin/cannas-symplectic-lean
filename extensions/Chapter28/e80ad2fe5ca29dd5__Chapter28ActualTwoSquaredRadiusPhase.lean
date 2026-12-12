import CannasHarness.Chapter28ActualRadialPhaseParameterNaturality

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
open scoped ContDiff
namespace CannasHarness.Chapter28ActualTwoSquaredRadiusPhase
open CannasHarness.Chapter28ActualClosedStripHadamard
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor
open CannasHarness.Chapter28ActualRadialPhaseParameterNaturality

abbrev TwoComplexParameters (P:Type) := (P × Complex) × Complex
abbrev TwoSquareParameters (P:Type) := (P×ℝ)×ℝ

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "X" => TwoComplexParameters P
local notation "Y" => TwoSquareParameters P

/-- Complex slots are stored as `((p,z₂),z₁)`, whereas the squared
coordinates are stored as `((p,s₁),s₂)`. -/
def twoComplexRadiusBox (C:Set P) (r₁ r₂:ℝ) : Set X :=
  complexRadiusBox (complexRadiusBox C r₂) r₁

def twoSquaredRadiusBox (C:Set P) (r₁ r₂:ℝ) : Set Y :=
  squaredRadiusBox (squaredRadiusBox C r₁) r₂

def actualTwoFirstRotation (a:Circle) (x:X) : X := (x.1,(a:Complex)*x.2)

def actualTwoSecondRotation (a:Circle) (x:X) : X := ((x.1.1,(a:Complex)*x.1.2),x.2)

def actualTwoSquaredRead (x:X) : Y := ((x.1.1,‖x.2‖^2),‖x.1.2‖^2)

def actualTwoSignedParameterRead (x:Y) : (P × Complex)×ℝ :=
  ((x.1.1,(x.2:Complex)),x.1.2)

def actualTwoSignedPhase (C:Set P) (r₁ r₂:ℝ) (f:X→Complex) (x:Y) : Complex :=
  actualCircleRadialFactor (complexRadiusBox C r₂) r₁ f (actualTwoSignedParameterRead x)

def actualTwoSquaredPhase (C:Set P) (r₁ r₂:ℝ) (f:X→Complex) : Y→Complex :=
  actualEvenSquareRead (actualTwoSignedPhase C r₁ r₂ f)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem actualTwoSquaredRead_mapsTo (C:Set P) (r₁ r₂:ℝ) :
    MapsTo actualTwoSquaredRead (twoComplexRadiusBox C r₁ r₂) (twoSquaredRadiusBox C r₁ r₂) := by
  intro x hx
  have h₁ : ‖x.2‖≤r₁ := mem_closedBall_zero_iff.mp hx.2
  have h₂ : ‖x.1.2‖≤r₂ := mem_closedBall_zero_iff.mp hx.1.2
  exact ⟨⟨hx.1.1,sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) h₁ 2⟩,
    sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) h₂ 2⟩

omit [NormedSpace ℝ P] in
private theorem complexRadiusBox_interior_nonempty (C:Set P) (r:ℝ) (hr:0<r)
    (hInt:(interior C).Nonempty) : (interior (complexRadiusBox C r)).Nonempty := by
  obtain ⟨p,hp⟩ := hInt
  rw [complexRadiusBox,interior_prod_eq]
  exact ⟨(p,0),hp,ball_subset_interior_closedBall (mem_ball_self hr)⟩

omit [NormedSpace ℝ P] in
private theorem squaredRadiusBox_interior_nonempty_local (C:Set P) (r:ℝ) (hr:0<r)
    (hInt:(interior C).Nonempty) : (interior (squaredRadiusBox C r)).Nonempty := by
  obtain ⟨p,hp⟩ := hInt
  have h : 0<r^2 := pow_pos hr 2
  rw [squaredRadiusBox,interior_prod_eq,interior_Icc]
  exact ⟨(p,r^2/2),hp,half_pos h,half_lt_self h⟩

/-- The OTHER complex slot rotates on the actual same parameter
body, and its symmetry is transferred to the first phase at all
nonnegative first radii, including zero. -/
theorem actualTwoFirstPhase_invariantInSecondSlot
    (C:Set P) (r₁ r₂:ℝ) (hr₁:0<r₁) (hr₂:0<r₂)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:X→Complex) (hf:ContDiffOn ℝ ∞ f (twoComplexRadiusBox C r₁ r₂))
    (hEq:ActualCircleRotationEquivariantOn f (twoComplexRadiusBox C r₁ r₂))
    (hInv:∀(a:Circle)(x:X),x∈twoComplexRadiusBox C r₁ r₂→f (actualTwoSecondRotation a x)=f x)
    (a:Circle) (x:(P × Complex)×ℝ) (hx:x∈squaredRadiusBox (complexRadiusBox C r₂) r₁) :
    actualCircleRadialFactor (complexRadiusBox C r₂) r₁ f ((x.1.1,(a:Complex)*x.1.2),x.2)=
      actualCircleRadialFactor (complexRadiusBox C r₂) r₁ f x := by
  let T : P × Complex→P × Complex := fun y↦(y.1,(a:Complex)*y.2)
  have hT : Continuous T := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hM : MapsTo T (complexRadiusBox C r₂) (complexRadiusBox C r₂) := by
    intro p hp
    refine ⟨hp.1,?_⟩
    have hp' : ‖p.2‖≤r₂ := mem_closedBall_zero_iff.mp hp.2
    change (a:Complex)*p.2∈closedBall (0:Complex) r₂
    rw [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,one_mul]
    exact hp'
  exact actualCircleRadialFactor_parameterInvariant (complexRadiusBox C r₂) r₁ hr₁
    (hCl.prod isClosed_closedBall) (hCv.prod (convex_closedBall _ _))
    (complexRadiusBox_interior_nonempty C r₂ hr₂ hInt) f hf hEq T hT.continuousOn hM (hInv a) x hx

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem actualTwoSignedParameterRead_mapsTo (C:Set P) (r₁ r₂:ℝ) :
    MapsTo actualTwoSignedParameterRead (signedRadiusBox (squaredRadiusBox C r₁) r₂)
      (squaredRadiusBox (complexRadiusBox C r₂) r₁) := by
  intro x hx
  refine ⟨⟨hx.1.1,?_⟩,hx.1.2⟩
  change (x.2:Complex)∈closedBall 0 r₂
  rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr hx.2

/-- After the first slot has genuinely acquired its squared
radius, the real meridian in the second slot is still smooth in
all remaining parameters and is even in the second signed radius. -/
theorem actualTwoSignedPhase_smooth_even (C:Set P) (r₁ r₂:ℝ) (hr₁:0<r₁) (hr₂:0<r₂)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:X→Complex) (hf:ContDiffOn ℝ ∞ f (twoComplexRadiusBox C r₁ r₂))
    (hEq:ActualCircleRotationEquivariantOn f (twoComplexRadiusBox C r₁ r₂))
    (hInv:∀(a:Circle)(x:X),x∈twoComplexRadiusBox C r₁ r₂→f (actualTwoSecondRotation a x)=f x) :
    ContDiffOn ℝ ∞ (actualTwoSignedPhase C r₁ r₂ f)
      (signedRadiusBox (squaredRadiusBox C r₁) r₂) ∧
      ∀x∈signedRadiusBox (squaredRadiusBox C r₁) r₂,
        actualTwoSignedPhase C r₁ r₂ f (x.1,-x.2)=actualTwoSignedPhase C r₁ r₂ f x := by
  have hL : ContDiff ℝ ∞ (actualTwoSignedParameterRead (P:=P)) := by
    have h1 : ContDiff ℝ ∞ (fun x:Y↦x.1.1) := by fun_prop
    have h2 : ContDiff ℝ ∞ (fun x:Y↦x.1.2) := by fun_prop
    have h3 : ContDiff ℝ ∞ (fun x:Y↦(x.2:Complex)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (h1.prodMk h3).prodMk h2
  have hA := actualCircleRadialFactor_smooth (complexRadiusBox C r₂) r₁ hr₁
    (hCl.prod isClosed_closedBall) (hCv.prod (convex_closedBall _ _))
    (complexRadiusBox_interior_nonempty C r₂ hr₂ hInt) f hf hEq
  constructor
  · exact hA.comp hL.contDiffOn (actualTwoSignedParameterRead_mapsTo C r₁ r₂)
  · intro x hx
    have h := actualTwoFirstPhase_invariantInSecondSlot C r₁ r₂ hr₁ hr₂ hCl hCv hInt f hf hEq hInv
      (-1) (actualTwoSignedParameterRead x) (actualTwoSignedParameterRead_mapsTo C r₁ r₂ hx)
    simpa only [actualTwoSignedPhase,actualTwoSignedParameterRead,Circle.coe_neg,Circle.coe_one,
      neg_one_mul,Complex.ofReal_neg] using h

/-- Joint smoothness and the actual full within-derivative on the
two-squared-radius corner. The derivative is the explicitly proved
integrated meridian lift with respect to the second axis and is
applied to the genuine first squared phase, not to bare square roots. -/
theorem actualTwoSquaredPhase_smooth_with_jet (C:Set P) (r₁ r₂:ℝ) (hr₁:0<r₁) (hr₂:0<r₂)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:X→Complex) (hf:ContDiffOn ℝ ∞ f (twoComplexRadiusBox C r₁ r₂))
    (hEq:ActualCircleRotationEquivariantOn f (twoComplexRadiusBox C r₁ r₂))
    (hInv:∀(a:Circle)(x:X),x∈twoComplexRadiusBox C r₁ r₂→f (actualTwoSecondRotation a x)=f x) :
    ContDiffOn ℝ ∞ (actualTwoSquaredPhase C r₁ r₂ f) (twoSquaredRadiusBox C r₁ r₂) ∧
    ∀x∈twoSquaredRadiusBox C r₁ r₂,HasFDerivWithinAt (actualTwoSquaredPhase C r₁ r₂ f)
      (actualEvenSquareLiftJet (squaredRadiusBox C r₁) r₂ (actualTwoSignedPhase C r₁ r₂ f)
        (actualSquareRootRead x)) (twoSquaredRadiusBox C r₁ r₂) x := by
  obtain ⟨hS,hEven⟩ := actualTwoSignedPhase_smooth_even C r₁ r₂ hr₁ hr₂ hCl hCv hInt f hf hEq hInv
  have hCL : IsClosed (squaredRadiusBox C r₁) := hCl.prod isClosed_Icc
  have hCV : Convex ℝ (squaredRadiusBox C r₁) := hCv.prod (convex_Icc _ _)
  have hI := squaredRadiusBox_interior_nonempty_local C r₁ hr₁ hInt
  exact ⟨actualEvenSquareRead_smooth (squaredRadiusBox C r₁) r₂ hr₂ hCL hCV hI _ hS hEven,
    actualEvenSquareRead_hasFDerivWithinAt (squaredRadiusBox C r₁) r₂ hr₂ hCL hCV hI _ hS hEven⟩

private theorem exists_actualCircle_rotate_realRadialPoint (z:Complex) :
    ∃a:Circle,(a:Complex)*(‖z‖:Complex)=z := by
  by_cases hz:z=0
  · exact ⟨1,by simp [hz]⟩
  have hn : ‖z‖≠0 := (norm_pos_iff.mpr hz).ne'
  let a : Circle := ⟨z/(‖z‖:Complex),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
    exact div_self hn)⟩
  exact ⟨a,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)⟩

theorem actualTwoSquaredPhase_factor (C:Set P) (r₁ r₂:ℝ) (hr₁:0<r₁) (hr₂:0<r₂)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:X→Complex) (hf:ContDiffOn ℝ ∞ f (twoComplexRadiusBox C r₁ r₂))
    (hEq:ActualCircleRotationEquivariantOn f (twoComplexRadiusBox C r₁ r₂))
    (hInv:∀(a:Circle)(x:X),x∈twoComplexRadiusBox C r₁ r₂→f (actualTwoSecondRotation a x)=f x)
    (x:X) (hx:x∈twoComplexRadiusBox C r₁ r₂) :
    f x=x.2*actualTwoSquaredPhase C r₁ r₂ f (actualTwoSquaredRead x) := by
  let b := actualCircleRadialFactor (complexRadiusBox C r₂) r₁ f
  let z₂ : Complex := (‖x.1.2‖:Complex)
  obtain ⟨a,ha⟩ := exists_actualCircle_rotate_realRadialPoint x.1.2
  have hx' := actualTwoSquaredRead_mapsTo C r₁ r₂ hx
  have hu : ((x.1.1,z₂),‖x.2‖^2)∈squaredRadiusBox (complexRadiusBox C r₂) r₁ := by
    refine ⟨⟨hx.1.1,?_⟩,hx'.1.2⟩
    change z₂∈closedBall (0:Complex) r₂
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x.1.2)]
    exact mem_closedBall_zero_iff.mp hx.1.2
  have hh := actualTwoFirstPhase_invariantInSecondSlot C r₁ r₂ hr₁ hr₂ hCl hCv hInt f hf hEq hInv
    a ((x.1.1,z₂),‖x.2‖^2) hu
  change b ((x.1.1,(a:Complex)*z₂),‖x.2‖^2)=b ((x.1.1,z₂),‖x.2‖^2) at hh
  rw [ha] at hh
  have hF := actualCircleRadialFactor_factor (complexRadiusBox C r₂) r₁ hr₁
    (hCv.prod (convex_closedBall _ _)) (complexRadiusBox_interior_nonempty C r₂ hr₂ hInt) f hf hEq x hx
  change f x=x.2*b (x.1,‖x.2‖^2) at hF
  rw [hF,hh]
  change x.2*b ((x.1.1,z₂),‖x.2‖^2)=
    x.2*b ((x.1.1,(Real.sqrt (‖x.1.2‖^2):Complex)),‖x.2‖^2)
  rw [Real.sqrt_sq (norm_nonneg _)]

theorem actualTwoSquaredPhase_unit (C:Set P) (r₁ r₂:ℝ) (hr₁:0<r₁) (hr₂:0<r₂)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:X→Complex) (hf:ContDiffOn ℝ ∞ f (twoComplexRadiusBox C r₁ r₂))
    (hEq:ActualCircleRotationEquivariantOn f (twoComplexRadiusBox C r₁ r₂))
    (hNorm:∀x∈twoComplexRadiusBox C r₁ r₂,‖f x‖=‖x.2‖) :
    ∀x∈twoSquaredRadiusBox C r₁ r₂,‖actualTwoSquaredPhase C r₁ r₂ f x‖=1 := by
  have h := actualCircleRadialFactor_unit (complexRadiusBox C r₂) r₁ hr₁
    (hCl.prod isClosed_closedBall) (hCv.prod (convex_closedBall _ _))
    (complexRadiusBox_interior_nonempty C r₂ hr₂ hInt) f hf hEq hNorm
  intro x hx
  exact h _ ((actualTwoSignedParameterRead_mapsTo C r₁ r₂).comp
    (actualSquareRootRead_mapsTo (squaredRadiusBox C r₁) r₂ hr₂) hx)

#print axioms actualTwoFirstPhase_invariantInSecondSlot
#print axioms actualTwoSquaredPhase_smooth_with_jet
#print axioms actualTwoSquaredPhase_factor
#print axioms actualTwoSquaredPhase_unit
end CannasHarness.Chapter28ActualTwoSquaredRadiusPhase
