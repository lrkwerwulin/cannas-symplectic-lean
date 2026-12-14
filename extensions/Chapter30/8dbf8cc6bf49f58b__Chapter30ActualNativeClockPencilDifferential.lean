import CannasHarness.Chapter30ActualNativePencilUniformTime

/-! The actual joint pencil has closed slices everywhere and its
literal parameter derivative equals the actual exterior derivative
of the native primitive when the original exact-difference formula
is supplied. No flow or tangent inverse is part of this lemma. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualJointPencil
open Ch30NativeChern Ch30ActualBasicBand Ch27NativePullback

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ,E) ∞ Q]
local notation "A₂" => E [⋀^Fin 2]→L[ℝ]ℝ
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => Q×Clock(r)

theorem actual_native_clock_relative_pencil_smooth_closed {r : ℝ}
    (w0 β : Form E Q 2) (hW : w0.IsSmooth) (hWc : w0.IsClosed)
    (hβ : β.IsSmooth) (hβc : β.IsClosed)
    (Γ : Form (E×ℝ) (Band(r)) 2) (hΓ : Γ.IsSmooth) (hΓc : Γ.IsClosed)
    (s : ℝ) (t : Clock(r)) :
    (actualNativeClockRelativePencil w0 β Γ s t).IsSmooth ∧
      (actualNativeClockRelativePencil w0 β Γ s t).IsClosed := by
  let g := Form.pullback (E:=E) (actualNativeClockSection t) Γ
  have hg : g.IsSmooth := native_pullback_smooth _ (actual_native_clock_section_smooth t) Γ hΓ
  have hgc : g.IsClosed := native_pullback_closed _ (actual_native_clock_section_smooth t) Γ hΓ hΓc
  have hForm (p : Q) : Form.inChart (actualNativeClockRelativePencil w0 β Γ s t) p =
      fun y => (Form.inChart w0 p y+(-t.val) • Form.inChart β p y) +
        s • (Form.inChart g p y+(-1:ℝ) • Form.inChart w0 p y) := by
    funext y
    rw [actual_native_clock_pencil_chart_formula]
    ext v
    simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul,g]
    ring
  constructor
  · intro p
    rw [hForm]
    exact ((hW p).add ((hβ p).const_smul _)).add (((hg p).add ((hW p).const_smul _)).const_smul _)
  · intro p y hy
    let V := (chartAt E p).target
    let A := Form.inChart w0 p
    let B := Form.inChart β p
    let C := Form.inChart g p
    let H₁ := A+(-t.val) • B
    let H₂ := C+(-1:ℝ) • A
    have hV : UniqueDiffWithinAt ℝ V y := (chartAt E p).open_target.uniqueDiffWithinAt hy
    have hd₁ : DifferentiableWithinAt ℝ A V y := ((hW p) y hy).differentiableWithinAt (by simp)
    have hd₂ : DifferentiableWithinAt ℝ B V y := ((hβ p) y hy).differentiableWithinAt (by simp)
    have hd₃ : DifferentiableWithinAt ℝ C V y := ((hg p) y hy).differentiableWithinAt (by simp)
    have h₁ : extDerivWithin H₁ V y=0 := by
      unfold H₁
      rw [extDerivWithin_add hV hd₁ (hd₂.const_smul (-t.val)),
        extDerivWithin_smul _ B hV,hWc p y hy,hβc p y hy,smul_zero,add_zero]
    have h₂ : extDerivWithin H₂ V y=0 := by
      unfold H₂
      rw [extDerivWithin_add hV hd₃ (hd₁.const_smul (-1:ℝ)),
        extDerivWithin_smul _ A hV,hgc p y hy,hWc p y hy,smul_zero,add_zero]
    have hds₁ : DifferentiableWithinAt ℝ H₁ V y := hd₁.add (hd₂.const_smul (-t.val))
    have hds₂ : DifferentiableWithinAt ℝ H₂ V y := hd₃.add (hd₁.const_smul (-1:ℝ))
    rw [hForm]
    change extDerivWithin (H₁+s • H₂) V y=0
    rw [extDerivWithin_add hV hds₁ (hds₂.const_smul s),
      extDerivWithin_smul _ H₂ hV,h₁,h₂,smul_zero,add_zero]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q] in
theorem actual_native_clock_pencil_derivative_exact {r : ℝ}
    (w0 β : Form E Q 2) (Γ : Form (E×ℝ) (Band(r)) 2)
    (s : ℝ) (t : Clock(r)) (q : Q) (α : Form E Q 1)
    (h : Form.pullback (E:=E) (actualNativeClockSection t) Γ-w0=Form.exteriorDerivative α) :
    HasDerivAt (fun u : ℝ => (show A₂ from actualNativeClockRelativePencil w0 β Γ u t q))
      (show A₂ from Form.exteriorDerivative α q) s := by
  have hT := actual_native_clock_pencil_parameter_derivative w0 β Γ s t q
  rw [h] at hT
  exact hT

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q] in
theorem actual_native_closed_two_exterior_zero
    (B : Form E Q 2) (hB : B.IsClosed) (q : Q) : Form.exteriorDerivative B q=0 := by
  let c := chartAt E q
  have hy : c q∈c.target := c.map_source (mem_chart_source _ _)
  change (extDerivWithin (Form.inChart B q) c.target (c q)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c q)=0
  rw [hB q _ hy]
  ext v
  rfl

#print axioms actual_native_clock_relative_pencil_smooth_closed
#print axioms actual_native_clock_pencil_derivative_exact
#print axioms actual_native_closed_two_exterior_zero
end CannasHarness.Smooth.Ch30ActualJointPencil
