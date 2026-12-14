import CannasHarness.Chapter30ActualNativeJointClockChart
import CannasHarness.Chapter27NativeSmoothClosedPullback

/-! A single actual three-variable native pencil between the affine
reference curvature form and the true pulled back moving reduction.
It has full joint smoothness in the actual local coordinates of both
parameters and the native base, and a literal derivative in the
internal Moser parameter, with signed endpoints. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualJointPencil
open Ch30NativeChern Ch30ActualBasicBand Ch27NativePullback

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,E×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => M×Clock(r)
local notation "A₂" => E [⋀^Fin 2]→L[ℝ]ℝ

def actualNativeClockRelativePencil {r : ℝ}
    (w0 β : Form E M 2) (Γ : Form (E×ℝ) (Band(r)) 2)
    (s : ℝ) (t : Clock(r)) : Form E M 2 :=
  w0-t.val • β+s • (Form.pullback (E:=E) (actualNativeClockSection t) Γ-w0)

theorem actual_native_clock_pencil_zero {r : ℝ}
    (w0 β : Form E M 2) (Γ : Form (E×ℝ) (Band(r)) 2) (t : Clock(r)) :
    actualNativeClockRelativePencil w0 β Γ 0 t=w0-t.val • β := by
  rw [actualNativeClockRelativePencil,zero_smul,add_zero]

theorem actual_native_clock_pencil_one {r : ℝ}
    (w0 β : Form E M 2) (Γ : Form (E×ℝ) (Band(r)) 2) (t : Clock(r)) :
    actualNativeClockRelativePencil w0 β Γ 1 t=
      Form.pullback (E:=E) (actualNativeClockSection t) Γ-t.val • β := by
  rw [actualNativeClockRelativePencil,one_smul]
  abel

theorem actual_native_clock_pencil_at_zero_clock {r : ℝ} (hr : 0<r)
    (w0 β : Form E M 2) (Γ : Form (E×ℝ) (Band(r)) 2)
    (h₀ : Form.pullback (E:=E) (actualNativeClockSection (bookNativeBandZero r hr)) Γ=w0)
    (s : ℝ) :
    actualNativeClockRelativePencil w0 β Γ s (bookNativeBandZero r hr)=w0 := by
  unfold actualNativeClockRelativePencil
  rw [h₀,sub_self,smul_zero,add_zero,show (bookNativeBandZero r hr).val=0 from rfl,zero_smul,sub_zero]

theorem actual_native_clock_pencil_chart_formula {r : ℝ}
    (w0 β : Form E M 2) (Γ : Form (E×ℝ) (Band(r)) 2)
    (s : ℝ) (t : Clock(r)) (p : M) (y : E) :
    Form.inChart (actualNativeClockRelativePencil w0 β Γ s t) p y =
      Form.inChart w0 p y-t.val • Form.inChart β p y+
        s • (Form.inChart (Form.pullback (E:=E) (actualNativeClockSection t) Γ) p y-Form.inChart w0 p y) := by
  ext v
  rfl

theorem actual_native_clock_pencil_parameter_derivative {r : ℝ}
    (w0 β : Form E M 2) (Γ : Form (E×ℝ) (Band(r)) 2)
    (s : ℝ) (t : Clock(r)) (q : M) :
    HasDerivAt (fun u : ℝ => (show A₂ from actualNativeClockRelativePencil w0 β Γ u t q))
      (show A₂ from (Form.pullback (E:=E) (actualNativeClockSection t) Γ-w0) q) s := by
  let A : A₂ := (w0-t.val • β) q
  let D : A₂ := (Form.pullback (E:=E) (actualNativeClockSection t) Γ-w0) q
  change HasDerivAt (fun u : ℝ => A+u • D) D s
  simpa only [id_eq,one_smul] using ((hasDerivAt_id s).smul_const D).const_add A

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_native_clock_relative_pencil_joint_smooth {r : ℝ}
    (w0 β : Form E M 2) (hw0 : w0.IsSmooth) (hβ : β.IsSmooth)
    (Γ : Form (E×ℝ) (Band(r)) 2) (hΓ : Γ.IsSmooth) (p : M) (τ : Clock(r)) :
    ContDiffOn ℝ ∞ (fun z : ℝ×(E×ℝ) =>
      Form.inChart (actualNativeClockRelativePencil w0 β Γ z.1 ((chartAt ℝ τ).symm z.2.2)) p z.2.1)
      (univ ×ˢ ((chartAt E p).target ×ˢ (chartAt ℝ τ).target)) := by
  let K := (chartAt E p).target ×ˢ (chartAt ℝ τ).target
  let U : Set (ℝ×(E×ℝ)) := univ ×ˢ K
  have hp : MapsTo (fun z : ℝ×(E×ℝ) => z.2.1) U (chartAt E p).target := fun _ h=>h.2.1
  have ht : MapsTo (fun z : ℝ×(E×ℝ) => z.2.2) U (chartAt ℝ τ).target := fun _ h=>h.2.2
  have hq : MapsTo (Prod.snd : ℝ×(E×ℝ)→E×ℝ) U K := fun _ h=>h.2
  have hO := (hw0 p).comp ((contDiff_fst.comp contDiff_snd).contDiffOn) hp
  have hB := (hβ p).comp ((contDiff_fst.comp contDiff_snd).contDiffOn) hp
  have hV := (actual_native_clock_chart_value_smooth τ).comp
    ((contDiff_snd.comp contDiff_snd).contDiffOn) ht
  have hS := (actual_native_joint_clock_chart_smooth Γ hΓ p τ).comp contDiff_snd.contDiffOn hq
  exact ((hO.sub (hV.smul hB)).add (contDiff_fst.contDiffOn.smul (hS.sub hO))).congr
    (fun z _ => actual_native_clock_pencil_chart_formula w0 β Γ z.1 ((chartAt ℝ τ).symm z.2.2) p z.2.1)

variable [FiniteDimensional ℝ E] in
theorem actual_native_clock_relative_pencil_internal_smooth {r : ℝ}
    (w0 β : Form E M 2) (hw0 : w0.IsSmooth) (hβ : β.IsSmooth)
    (Γ : Form (E×ℝ) (Band(r)) 2) (hΓ : Γ.IsSmooth)
    (p : M) (t : Clock(r)) :
    ContDiffOn ℝ ∞
      (fun z : ℝ×E => Form.inChart (actualNativeClockRelativePencil w0 β Γ z.1 t) p z.2)
      (univ ×ˢ (chartAt E p).target) := by
  let b := Form.pullback (E:=E) (actualNativeClockSection t) Γ
  have hb : b.IsSmooth := native_pullback_smooth _ (actual_native_clock_section_smooth t) Γ hΓ
  let U : Set (ℝ×E) := univ ×ˢ (chartAt E p).target
  have hq : MapsTo (Prod.snd : ℝ×E→E) U (chartAt E p).target := fun _ h=>h.2
  have hO := (hw0 p).comp contDiff_snd.contDiffOn hq
  have hB := (hβ p).comp contDiff_snd.contDiffOn hq
  have hG := (hb p).comp contDiff_snd.contDiffOn hq
  exact ((hO.sub (hB.const_smul t.val)).add (contDiff_fst.contDiffOn.smul (hG.sub hO))).congr
    (fun z _ => actual_native_clock_pencil_chart_formula w0 β Γ z.1 t p z.2)

#print axioms actual_native_clock_pencil_zero
#print axioms actual_native_clock_pencil_one
#print axioms actual_native_clock_pencil_at_zero_clock
#print axioms actual_native_clock_pencil_parameter_derivative
#print axioms actual_native_clock_relative_pencil_joint_smooth
#print axioms actual_native_clock_relative_pencil_internal_smooth
end CannasHarness.Smooth.Ch30ActualJointPencil
