import CannasHarness.Chapter30ActualBookAmbientAngleChart
import CannasHarness.Chapter30ActualBookAngleClockParameterJet

/-! Identify the actual ambient form on the constructed chart
using the genuine band pullback identity and exact local jets.
No relation is substituted for the chart or its derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {B Z M F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin (2*n))) B]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*n))) ∞ B]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2*(n+1)))) M]
local notation "E" => EuclideanSpace ℝ (Fin (2*n))
local notation "V" => EuclideanSpace ℝ (Fin (2*(n+1)))
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IZ" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IS" => ModelWithCorners.prod IP IR
local notation "IX" => 𝓘(ℝ,(E×ℝ)×ℝ)
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {U : Opens B} {D : Opens Z} {O : Opens M}
local notation "J" => nativeMomentInterval c
local notation "X" => (U×actualBookOpenTurn)×J

/-- Pointwise true native tensor transport through the actual
constructed additional chart. This identifies the actual
form with the actual model form on the parameter tangents. -/
theorem actual_book_ambient_angle_chart_native_eval
    (hc : 0<c) (hU : Nonempty U) (b : B)
    (d : Diffeomorph IP IZ (U×actualBookOpenTurn) D ∞)
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (w : Form V M 2) (σ : Form (F×ℝ) (Z×J) 2)
    (hσ : (Form.pullback (fun p : Z×J => (ψ p:M)) w : Form (F×ℝ) (Z×J) 2)=σ)
    (e : OpenPartialHomeomorph V M)
    (hs : e.source=(actualBookAngleClockParameters (n:=n) U hU b c hc).source)
    (hChart : ∀ y∈e.source, let q := actualBookAngleClockParameters (n:=n) U hU b c hc y
      e y=(ψ (d q.1,q.2):M))
    (x : V) (hx : x∈e.source) (u v : V) :
    let p := actualBookAngleClockParameters (n:=n) U hU b c hc
    let f : X→Z×J := fun q => (d q.1,q.2)
    let T : V→L[ℝ] ((E×ℝ)×ℝ) := mfderiv IV IS p x
    Form.eval₂ (Form.pullback e w : Form V V 2) x u v =
      Form.eval₂ (Form.pullback f σ : Form ((E×ℝ)×ℝ) X 2) (p x) (T u) (T v) := by
  let p := actualBookAngleClockParameters (n:=n) U hU b c hc
  let f : X→Z×J := fun q => (d q.1,q.2)
  let a : Z×J→M := fun q => (ψ q:M)
  let T : V→L[ℝ] ((E×ℝ)×ℝ) := mfderiv IV IS p x
  have hx' : x∈p.source := hs ▸ hx
  have hIS : IS=IX := by simp only [modelWithCornersSelf_prod]
  have ht : MDifferentiableAt IV IS p x :=
    ((actual_book_angle_clock_parameter_smooth (n:=n) U hU b c hc).contMDiffAt
      (p.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
  have hF : ContMDiff IS IT ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_subtype_val.comp d.contMDiff).prodMap contMDiff_id
  have hf : MDifferentiableAt IS IT f (p x) := hF.mdifferentiableAt (by simp)
  have ha : MDifferentiableAt IT IV a (f (p x)) :=
    (contMDiff_subtype_val.comp ψ.contMDiff).mdifferentiableAt (by simp)
  have he : (e : V→M)=ᶠ[𝓝 x] a∘(f∘p) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hChart y hy
  let Dₑ : V→L[ℝ] V := mfderiv IV IV e x
  let D₁ : V→L[ℝ] V := mfderiv IV IV (a∘(f∘p)) x
  let D₂ : V→L[ℝ] (F×ℝ) := mfderiv IV IT (f∘p) x
  let DA : (F×ℝ)→L[ℝ] V := mfderiv IT IV a (f (p x))
  let DF : ((E×ℝ)×ℝ)→L[ℝ] (F×ℝ) := mfderiv IS IT f (p x)
  have hE₁ : Dₑ=D₁ := he.mfderiv_eq
  have h₁ : D₁=DA.comp D₂ := mfderiv_comp x ha (hf.comp x ht)
  have h₂ : D₂=DF.comp T := mfderiv_comp x hf ht
  have hTotal : Dₑ=DA.comp (DF.comp T) := by rw [hE₁,h₁,h₂]
  have hfx : e x=a (f (p x)) := he.eq_of_nhds
  have hDF : (show ((E×ℝ)×ℝ)→L[ℝ] (F×ℝ) from mfderiv IX IT f (p x))=DF := by
    unfold DF
    rw [hIS]
  change Form.eval₂ (Form.pullback e w : Form V V 2) x u v =
    Form.eval₂ (Form.pullback f σ : Form ((E×ℝ)×ℝ) X 2) (p x) (T u) (T v)
  calc
    _ = Form.eval₂ w (e x) (Dₑ u) (Dₑ v) := actual_native_form_eval₂_pullback e w x u v
    _ = Form.eval₂ w (a (f (p x))) (DA (DF (T u))) (DA (DF (T v))) := by
      rw [hfx,hTotal]
      rfl
    _ = Form.eval₂ (Form.pullback a w : Form (F×ℝ) (Z×J) 2)
        (f (p x)) (DF (T u)) (DF (T v)) :=
      (actual_native_form_eval₂_pullback a w _ _ _).symm
    _ = Form.eval₂ σ (f (p x)) (DF (T u)) (DF (T v)) := by rw [hσ]
    _ = _ := by
      rw [actual_native_form_eval₂_pullback f σ,hDF]

#print axioms actual_book_ambient_angle_chart_native_eval
end CannasHarness.Smooth.Ch30BookCircle
