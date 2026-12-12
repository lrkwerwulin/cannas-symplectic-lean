import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28ActualBookPolarDerivative

def bookPolarAngularFactor (t : ℝ) : ℂ := (Circle.exp (2*Real.pi*t) : ℂ)

theorem bookPolarAngularFactor_unit (t : ℝ) : ‖bookPolarAngularFactor t‖=1 :=
  Circle.norm_coe _

/-- The literal stock period-one angular derivative, with 2π not
suppressed by identifying real angles with radians. -/
theorem bookPolarAngularFactor_hasDerivAt (t : ℝ) :
    HasDerivAt bookPolarAngularFactor (((2*Real.pi:ℝ):ℂ)*Complex.I*bookPolarAngularFactor t) t := by
  let L : ℝ→L[ℝ]ℂ := (((2*Real.pi:ℝ):ℂ)*Complex.I) • Complex.ofRealCLM
  have h := (Complex.hasStrictFDerivAt_exp_real (L t)).hasFDerivAt.comp_hasDerivAt t L.hasDerivAt
  have he : (Complex.exp ∘ L)=bookPolarAngularFactor := by
    funext u
    unfold Function.comp bookPolarAngularFactor
    rw [Circle.coe_exp,Complex.ofReal_mul]
    change Complex.exp ((((2*Real.pi:ℝ):ℂ)*Complex.I)*(u:ℂ))=_
    congr 1
    ring
  rw [he] at h
  have hL : L 1=((2*Real.pi:ℝ):ℂ)*Complex.I := by change _*(1:ℂ)=_;rw [mul_one]
  change HasDerivAt bookPolarAngularFactor (Complex.exp (L t) * L 1) t at h
  have ht : Complex.exp (L t)=bookPolarAngularFactor t := congrFun he t
  rw [hL, ht, mul_comm (bookPolarAngularFactor t)] at h
  exact h

/-- The actual complex polar coordinates with a fixed unit anchor.
The formula itself is defined at zero, but the derivative is asserted
only on the true positive-radius region. -/
def bookPolarScalar (a : ℂ) (p : ℝ×ℝ) : ℂ :=
  a*(bookPolarAngularFactor p.1*((Real.sqrt p.2:ℝ):ℂ))

def bookPolarScalarDifferential (a : ℂ) (p : ℝ×ℝ) : (ℝ×ℝ)→L[ℝ]ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    (a*bookPolarAngularFactor p.1*(((2*Real.pi*Real.sqrt p.2:ℝ):ℂ)*Complex.I))+
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
    (a*bookPolarAngularFactor p.1*((1/(2*Real.sqrt p.2):ℝ):ℂ))

theorem bookPolarScalarDifferential_apply (a : ℂ) (p v : ℝ×ℝ) :
    bookPolarScalarDifferential a p v=a*bookPolarAngularFactor p.1*
      ((((v.2/(2*Real.sqrt p.2):ℝ):ℂ)+((2*Real.pi*Real.sqrt p.2*v.1:ℝ):ℂ)*Complex.I)) := by
  unfold bookPolarScalarDifferential
  have h1 : ContinuousLinearMap.fst ℝ ℝ ℝ v=v.1 := rfl
  have h2 : ContinuousLinearMap.snd ℝ ℝ ℝ v=v.2 := rfl
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,h1,h2,Complex.real_smul]
  push_cast
  ring

theorem bookPolarScalar_hasFDerivAt (a : ℂ) (p : ℝ×ℝ) (hp : 0<p.2) :
    HasFDerivAt (bookPolarScalar a) (bookPolarScalarDifferential a p) p := by
  let L1 := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hθ := (bookPolarAngularFactor_hasDerivAt p.1).hasFDerivAt.comp p L1.hasFDerivAt
  have hR := (Real.hasDerivAt_sqrt hp.ne').hasFDerivAt.comp p L2.hasFDerivAt
  have hC := Complex.ofRealCLM.hasFDerivAt.comp p hR
  have hD := (hθ.mul hC).const_smul a
  apply hD.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  rw [bookPolarScalarDifferential_apply]
  change a*(bookPolarAngularFactor p.1 * (((v.2 • (1/(2*Real.sqrt p.2)):ℝ):ℂ))+
    (Real.sqrt p.2:ℂ) * (v.1 • (((2*Real.pi:ℝ):ℂ)*Complex.I*bookPolarAngularFactor p.1)))=_
  rw [Complex.real_smul,smul_eq_mul]
  push_cast
  ring

variable {ι : Type} [Fintype ι]
local notation "V" => (ι→ℝ)
local notation "P" => (V × V)

/-- Ordered as (period-one angles, squared moment radii). -/
def finiteBookPolar (a : ι→ℂ) (p : P) : ι→ℂ :=
  fun i ↦ bookPolarScalar (a i) (p.1 i,p.2 i)

def finiteBookPolarPairProjection (i : ι) : P→L[ℝ](ℝ×ℝ) :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι↦ℝ) i).comp (ContinuousLinearMap.fst ℝ V V)).prod
   ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι↦ℝ) i).comp (ContinuousLinearMap.snd ℝ V V))

def finiteBookPolarDifferential (a : ι→ℂ) (p : P) : P→L[ℝ](ι→ℂ) :=
  ContinuousLinearMap.pi (fun i ↦ (bookPolarScalarDifferential (a i) (p.1 i,p.2 i)).comp
    (finiteBookPolarPairProjection i))

omit [Fintype ι] in
theorem finiteBookPolarDifferential_apply (a : ι→ℂ) (p v : P) (i : ι) :
    finiteBookPolarDifferential a p v i=bookPolarScalarDifferential (a i) (p.1 i,p.2 i) (v.1 i,v.2 i) := rfl

theorem finiteBookPolar_hasFDerivAt (a : ι→ℂ) (p : P) (hp : ∀i,0<p.2 i) :
    HasFDerivAt (finiteBookPolar a) (finiteBookPolarDifferential a p) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact (bookPolarScalar_hasFDerivAt (a i) (p.1 i,p.2 i) (hp i)).comp p
    (finiteBookPolarPairProjection i).hasFDerivAt
end CannasHarness.Chapter28ActualBookPolarDerivative
