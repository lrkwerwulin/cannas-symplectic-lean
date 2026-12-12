import CannasHarness.Chapter28ActualStockPeriodExponentialJet
import CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
import CannasHarness.Chapter28ActualConvexRadialTwoFormData

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeHamiltonianGaugeVariation
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualConvexRadialTwoFormData

variable {N E M:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iᴬ" => 𝓘(ℝ,Vᵃ)
local notation "Iᴮ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold Iɢ ∞ G := standardCircleProductIsManifold N

omit [Fintype N] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
@[reducible] private def actualGaugeNativeAction (ψ:SmoothAction Dɢ G E M) : MulAction G M where
  smul := ψ.action
  one_smul := ψ.one
  mul_smul := ψ.mul

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actualStockGaugeGenerator_fundamental
    (ψ:SmoothAction Dɢ G E M) (x:M) (v:Vᵃ) :
    letI := actualGaugeNativeAction ψ
    actualStockPeriodGenerator (K:=N) (E:=E) x v=
      ψ.fundamental (actualStockPeriodExponentialJet v) x := by
  letI := actualGaugeNativeAction ψ
  let orbit := fun z:G↦ψ.action z x
  have ho : ContMDiff Iɢ Iₘ ∞ orbit := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have ha : MDifferentiableAt Iᴬ Iɢ (actualStockPeriodExp (K:=N)) 0 :=
    actualStockPeriodExp_native_smooth.mdifferentiableAt (by simp)
  have h := mfderiv_comp_of_eq (ho.mdifferentiableAt (x:=(1:G)) (by simp)) ha
    (actualStockPeriodExp_zero (K:=N))
  have hh := congrArg (fun A:Vᵃ→L[ℝ]E↦A v) h
  change actualStockPeriodGenerator (K:=N) (E:=E) x v=
    (mfderiv Iɢ Iₘ orbit (actualStockPeriodExp (0:Vᵃ)):Dɢ→L[ℝ]E)
      (actualStockPeriodExponentialJet v) at hh
  rw [actualStockPeriodExp_zero] at hh
  exact hh

theorem actualNativeGaugeMomentDerivative_pair
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hμ:IsMomentMap ψ η μ) (x:M) (v:E) (a:Dɢ) :
    (show V from (mfderiv Iₘ Iᴮ μ x:E→L[ℝ]V) v) a=Form.eval₂ η.form x (ψ.fundamental a x) v := by
  let L := ContinuousLinearMap.apply ℝ ℝ a
  have h := (L.hasFDerivAt.hasMFDerivAt.comp x
    (hμ.smooth.mdifferentiableAt (x:=x) (by simp)).hasMFDerivAt).mfderiv
  have h' := congrArg (fun T:E→L[ℝ]ℝ↦T v) h
  exact h'.symm.trans (hμ.hamiltonian a x v)

theorem actualNativeGaugeMomentDerivative_vertical_zero
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hμ:IsMomentMap ψ η μ) (x:M) (a:Dɢ) :
    (mfderiv Iₘ Iᴮ μ x:E→L[ℝ]V) (ψ.fundamental a x)=0 := by
  let f := fun z:G↦ψ.action z x
  have hf : ContMDiff Iɢ Iₘ ∞ f := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h := mfderiv_comp_of_eq (hμ.smooth.mdifferentiableAt (x:=x) (by simp))
    (hf.mdifferentiableAt (x:=(1:G)) (by simp)) (ψ.one x)
  have hEq : μ∘f=fun _ : G↦μ x := funext (fun g↦actualOriginalMoment_invariant_of_abelian ψ η μ hμ g x)
  rw [hEq,mfderiv_const] at h
  have hh := (congrArg (fun T:Dɢ→L[ℝ]V↦T a) h).symm
  change (mfderiv Iₘ Iᴮ μ (f 1):E→L[ℝ]V) (ψ.fundamental a x)=0 at hh
  rw [show f 1=x from ψ.one x] at hh
  exact hh

omit [Fintype N] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem eval₂_add1 (W:Form E M 2) (x:M) (u v w:E) :
    Form.eval₂ W x (u+v) w=Form.eval₂ W x u w+Form.eval₂ W x v w := by
  have h (z:E) : Function.update (![0,w]:Fin 2→E) (0:Fin 2) z=![z,w] := by
    funext i;fin_cases i <;> simp
  change W x ![u+v,w]=W x ![u,w]+W x ![v,w]
  simpa only [h] using (W x).map_update_add (![0,w]) 0 u v

omit [Fintype N] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem eval₂_swap (W:Form E M 2) (x:M) (u v:E) :
    Form.eval₂ W x v u= -Form.eval₂ W x u v := by
  change W x ![v,u]= -W x ![u,v]
  exact actualRadialTwoForm_swap (E:=E) (W x) u v

omit [Fintype N] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem eval₂_add2 (W:Form E M 2) (x:M) (u v w:E) :
    Form.eval₂ W x u (v+w)=Form.eval₂ W x u v+Form.eval₂ W x u w := by
  rw [eval₂_swap W x (v+w) u,eval₂_add1,eval₂_swap W x u v,eval₂_swap W x u w]
  abel

omit [Fintype N] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actualGaugePullback_eval (b:M→M) (W:Form E M 2) (x:M) (u v:E) :
    let L : E→L[ℝ]E := mfderiv Iₘ Iₘ b x
    Form.eval₂ (Form.pullback b W) x u v=Form.eval₂ W (b x) (L u) (L v) := by
  let L : E→L[ℝ]E := mfderiv Iₘ Iₘ b x
  change W (b x) (L ∘ ![u,v])=W (b x) ![L u,L v]
  apply congrArg (W (b x));funext i;fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual native derivative of the moving period-one gauge
is computed after subtracting the angle at the point; the constant
rotation acts only after the fundamental-plus-identity variation. -/
theorem actualNativeGauge_hasMFDerivAt
    (ψ:SmoothAction Dɢ G E M) (b:M→M) (a:M→Vᵃ) (g:G) (x:M)
    (A:E→L[ℝ]Vᵃ) (ha:HasMFDerivAt Iₘ Iᴬ a x A)
    (hb:b=ᶠ[𝓝 x](fun y↦ψ.action (g*actualStockPeriodExp (a y)) y)) :
    let gx := g*actualStockPeriodExp (a x)
    ∀v:E,(mfderiv Iₘ Iₘ b x:E→L[ℝ]E) v=
      (mfderiv Iₘ Iₘ (ψ.action gx) x:E→L[ℝ]E)
        ((show E from ψ.fundamental (actualStockPeriodExponentialJet (A v)) x)+v) := by
  intro gx v
  letI := actualGaugeNativeAction ψ
  let F₁ : M→Vᵃ×M := fun y↦(a y-a x,y)
  let F₂ : (Vᵃ×M)→M := actualStockPeriodAction (K:=N)
  let F₃ : M→M := ψ.action gx
  have hA : HasMFDerivAt Iₘ Iᴬ (fun y↦a y-a x) x A := by
    have hc := hasMFDerivAt_const (I:=Iₘ) (I':=Iᴬ) (a x) x
    change HasMFDerivAt Iₘ Iᴬ (a-fun _ : M↦a x) x A
    simpa only [sub_zero] using ha.sub hc
  have h₁ : HasMFDerivAt Iₘ (Iᴬ.prod Iₘ) F₁ x (A.prod (ContinuousLinearMap.id ℝ E)) :=
    hA.prodMk (hasMFDerivAt_id x)
  have hF₁ : F₁ x=((0:Vᵃ),x) := Prod.ext (sub_self _) rfl
  have hF₂ : F₂ (F₁ x)=x := (congrArg F₂ hF₁).trans (actualStockPeriodAction_zero (K:=N) x)
  have h₂ : ContMDiff (Iᴬ.prod Iₘ) Iₘ ∞ F₂ := actualStockPeriodAction_native_smooth (K:=N) ψ.smooth
  have h₃ : ContMDiff Iₘ Iₘ ∞ F₃ := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have he : b=ᶠ[𝓝 x] F₃∘(F₂∘F₁) := hb.mono (fun y hy↦by
    rw [hy]
    change ψ.action (g*actualStockPeriodExp (a y)) y=
      ψ.action gx (ψ.action (actualStockPeriodExp (a y-a x)) y)
    rw [←ψ.mul]
    apply congrArg (fun h:G↦ψ.action h y)
    change g*actualStockPeriodExp (a y)=(g*actualStockPeriodExp (a x))*actualStockPeriodExp (a y-a x)
    rw [mul_assoc,←actualStockPeriodExp_add,show a x+(a y-a x)=a y from by abel])
  let B₁ : E→L[ℝ](Vᵃ×E) := A.prod (ContinuousLinearMap.id ℝ E)
  let B₂ : (Vᵃ×E)→L[ℝ]E := mfderiv (Iᴬ.prod Iₘ) Iₘ F₂ (F₁ x)
  let B₃ : E→L[ℝ]E := mfderiv Iₘ Iₘ F₃ (F₂ (F₁ x))
  have hh₂ : HasMFDerivAt Iₘ Iₘ (F₂∘F₁) x (B₂.comp B₁) :=
    (h₂.mdifferentiableAt (x:=F₁ x) (by simp)).hasMFDerivAt.comp x h₁
  have hh₃' : HasMFDerivAt Iₘ Iₘ F₃ ((F₂∘F₁) x) B₃ :=
    (h₃.mdifferentiableAt (x:=F₂ (F₁ x)) (by simp)).hasMFDerivAt
  have hh₃ : HasMFDerivAt Iₘ Iₘ (F₃∘(F₂∘F₁)) x (B₃.comp (B₂.comp B₁)) := hh₃'.comp x hh₂
  have hD := congrArg (fun L:E→L[ℝ]E↦L v) (hh₃.congr_of_eventuallyEq he).mfderiv
  change (mfderiv Iₘ Iₘ b x:E→L[ℝ]E) v=
    (mfderiv Iₘ Iₘ F₃ (F₂ (F₁ x)):E→L[ℝ]E)
      ((mfderiv (Iᴬ.prod Iₘ) Iₘ F₂ (F₁ x):(Vᵃ×E)→L[ℝ]E) (A v,v)) at hD
  rw [hF₂,hF₁] at hD
  let T : (Vᵃ×E)→L[ℝ]E := mfderiv (Iᴬ.prod Iₘ) Iₘ F₂ ((0:Vᵃ),x)
  let P : E→L[ℝ]E := mfderiv Iₘ Iₘ F₃ x
  have hh : T (A v,v)=(show E from ψ.fundamental (actualStockPeriodExponentialJet (A v)) x)+v :=
    (actualStockPeriodAction_at_zero_jet (K:=N) ψ.smooth x (A v) v).trans
      (congrArg (fun u:E↦u+v) (actualStockGaugeGenerator_fundamental ψ x (A v)))
  exact hD.trans (congrArg (fun z:E↦P z) hh)

/-- Exact signed difference of the genuine pulled-back form under
the actual moving native period-one action. The result is stated
using the original moment derivative and full original Ω. -/
theorem actualNativeHamiltonianGauge_pullbackEval
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (b:M→M) (a:M→Vᵃ) (g:G) (x:M) (A:E→L[ℝ]Vᵃ)
    (ha:HasMFDerivAt Iₘ Iᴬ a x A)
    (hb:b=ᶠ[𝓝 x](fun y↦ψ.action (g*actualStockPeriodExp (a y)) y)) (v w:E) :
    let dμ : E→L[ℝ]V := mfderiv Iₘ Iᴮ μ x
    Form.eval₂ (Form.pullback b η.form) x v w=Form.eval₂ η.form x v w+
      dμ w (actualStockPeriodExponentialJet (A v))-dμ v (actualStockPeriodExponentialJet (A w)) := by
  intro dμ
  let gx := g*actualStockPeriodExp (a x)
  let X : E→E := fun z:E↦ψ.fundamental (actualStockPeriodExponentialJet (A z)) x
  have hbx : b x=ψ.action gx x := hb.self_of_nhds
  have hJ (z:E) : (mfderiv Iₘ Iₘ b x:E→L[ℝ]E) z=
      (mfderiv Iₘ Iₘ (ψ.action gx) x:E→L[ℝ]E) (X z+z) :=
    actualNativeGauge_hasMFDerivAt ψ b a g x A ha hb z
  let Db : E→L[ℝ]E := mfderiv Iₘ Iₘ b x
  let Dg : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action gx) x
  have hA : Form.eval₂ (Form.pullback b η.form) x v w=Form.eval₂ η.form x (X v+v) (X w+w) := by
    calc
      _ = Form.eval₂ η.form (b x) (Db v) (Db w) := actualGaugePullback_eval b η.form x v w
      _ = Form.eval₂ η.form (ψ.action gx x) (Dg (X v+v)) (Dg (X w+w)) := by
        rw [hbx,show Db v=Dg (X v+v) from hJ v,show Db w=Dg (X w+w) from hJ w]
      _ = Form.eval₂ (Form.pullback (ψ.action gx) η.form) x (X v+v) (X w+w) :=
        (actualGaugePullback_eval (ψ.action gx) η.form x _ _).symm
      _ = _ := congrArg (fun Ω:Form E M 2↦Form.eval₂ Ω x (X v+v) (X w+w)) (hψ gx)
  have hV : Form.eval₂ η.form x (X v) w=dμ w (actualStockPeriodExponentialJet (A v)) :=
    (actualNativeGaugeMomentDerivative_pair ψ η μ hμ x w _).symm
  have hW : Form.eval₂ η.form x v (X w)= -dμ v (actualStockPeriodExponentialJet (A w)) := by
    exact (eval₂_swap η.form x (X w) v).trans
      (congrArg Neg.neg (actualNativeGaugeMomentDerivative_pair ψ η μ hμ x v _).symm)
  have hZ : Form.eval₂ η.form x (X v) (X w)=0 := by
    have hh : dμ (X w)=0 := actualNativeGaugeMomentDerivative_vertical_zero ψ η μ hμ x _
    calc
      _ = dμ (X w) (actualStockPeriodExponentialJet (A v)) :=
        (actualNativeGaugeMomentDerivative_pair ψ η μ hμ x (X w) _).symm
      _ = _ := by rw [hh,zero_apply]
  rw [hA,eval₂_add1,eval₂_add2,eval₂_add2,hV,hW,hZ]
  abel

#print axioms actualNativeGaugeMomentDerivative_pair
#print axioms actualNativeGaugeMomentDerivative_vertical_zero
#print axioms actualNativeGauge_hasMFDerivAt
#print axioms actualNativeHamiltonianGauge_pullbackEval
end CannasHarness.Chapter28ActualNativeHamiltonianGaugeVariation
