import CannasHarness.Chapter11HoferNativeCRTestJacobian

/-! Exact first-order CR energy for the actual standard quarter turn
in the reflected source chart. The four-square energy is Euclidean
in coordinates, not a misidentification with the product max norm. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13200000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set MeasureTheory Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

def nativeHoferCRCoordSquare (w : W) : ℝ :=
  w.1.1^2+w.1.2^2+w.2.1^2+w.2.2^2

theorem native_hofer_CR_coord_square_nonneg (w : W) : 0≤nativeHoferCRCoordSquare w := by
  unfold nativeHoferCRCoordSquare
  positivity

theorem native_hofer_CR_coord_square_continuous : Continuous nativeHoferCRCoordSquare := by
  unfold nativeHoferCRCoordSquare
  fun_prop

theorem native_hofer_CR_test_partial_continuous
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : P→Y) (hf : ContDiff ℝ ∞ f) (e : P) :
    Continuous (fun z=>fderiv ℝ f z e) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hD.continuous.clm_apply continuous_const

def nativeHoferCRTestResidual (C : P→W→L[ℝ]W) (f : P→W) (z : P) : W :=
  fderiv ℝ f z domainT-C z (fderiv ℝ f z domainS)

def nativeHoferCRTestGradientSquare (f : P→W) (z : P) : ℝ :=
  nativeHoferCRCoordSquare (fderiv ℝ f z domainS)+nativeHoferCRCoordSquare (fderiv ℝ f z domainT)

def nativeHoferCRTestResidualSquare (C : P→W→L[ℝ]W) (f : P→W) (z : P) : ℝ :=
  nativeHoferCRCoordSquare (nativeHoferCRTestResidual C f z)

theorem native_hofer_CR_test_gradient_square_continuous (f : P→W) (hf : ContDiff ℝ ∞ f) :
    Continuous (nativeHoferCRTestGradientSquare f) :=
  (native_hofer_CR_coord_square_continuous.comp
    (native_hofer_CR_test_partial_continuous f hf domainS)).add
    (native_hofer_CR_coord_square_continuous.comp (native_hofer_CR_test_partial_continuous f hf domainT))

theorem native_hofer_CR_test_residual_square_continuousOn (C : P→W→L[ℝ]W) (f : P→W)
    (hf : ContDiff ℝ ∞ f) {U : Set P} (hC : ContinuousOn C U) :
    ContinuousOn (nativeHoferCRTestResidualSquare C f) U :=
  native_hofer_CR_coord_square_continuous.comp_continuousOn
    ((native_hofer_CR_test_partial_continuous f hf domainT).continuousOn.sub
      (hC.clm_apply (native_hofer_CR_test_partial_continuous f hf domainS).continuousOn))

def nativeHoferCRTestCross (p q : W) : ℝ :=
  (p.1.1*q.2.1-q.1.1*p.2.1)+(p.1.2*q.2.2-q.1.2*p.2.2)

theorem native_hofer_CR_standard_square_expansion (p q : W) :
    nativeHoferCRCoordSquare (q-nativeHoferBoundaryStandardJ p)=
      nativeHoferCRCoordSquare p+nativeHoferCRCoordSquare q-2*nativeHoferCRTestCross p q := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases q with ⟨⟨e,f⟩,⟨g,h⟩⟩
  change (e- -c)^2+(f- -d)^2+(g-a)^2+(h-b)^2=
    (a^2+b^2+c^2+d^2)+(e^2+f^2+g^2+h^2)-2*((a*g-e*c)+(b*h-f*d))
  ring

theorem native_hofer_CR_test_scalar_jacobian_continuous (u v : P→ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : Continuous (nativeHoferCRTestJacobian u v) :=
  ((native_hofer_CR_test_partial_continuous u hu domainS).mul
    (native_hofer_CR_test_partial_continuous v hv domainT)).sub
    ((native_hofer_CR_test_partial_continuous u hu domainT).mul
      (native_hofer_CR_test_partial_continuous v hv domainS))

theorem NativeHoferCRTestZeroFaces.comp_zero
    {Z Y : Type*} [Zero Z] [Zero Y] {f : P→Z} {a b c d : ℝ}
    (h : NativeHoferCRTestZeroFaces f a b c d) (g : Z→Y) (hg : g 0=0) :
    NativeHoferCRTestZeroFaces (g∘f) a b c d :=
  ⟨fun t ht=>by simp only [Function.comp_apply,h.left t ht,hg],
    fun t ht=>by simp only [Function.comp_apply,h.right t ht,hg],
    fun s hs=>by simp only [Function.comp_apply,h.lower s hs,hg],
    fun s hs=>by simp only [Function.comp_apply,h.upper s hs,hg]⟩

/-- The literal four-coordinate sum of both squared partials is the
integral of the squared constant-CR operator. No matrix perturbation
or boundary elliptic theory enters this identity. -/
theorem actual_native_hofer_standard_CR_rectangle_energy_identity
    (f : P→W) (hf : ContDiff ℝ ∞ f) (a b c d : ℝ) (hab : a≤b) (hcd : c≤d)
    (hFace : NativeHoferCRTestZeroFaces f a b c d) :
    nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare (fun _=>nativeHoferBoundaryStandardJ) f)=
      nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare f) := by
  let x₀ : P→ℝ := fun z=>(f z).1.1
  let x₁ : P→ℝ := fun z=>(f z).1.2
  let y₀ : P→ℝ := fun z=>(f z).2.1
  let y₁ : P→ℝ := fun z=>(f z).2.2
  have hx₀ : ContDiff ℝ ∞ x₀ := hf.fst.fst
  have hx₁ : ContDiff ℝ ∞ x₁ := hf.fst.snd
  have hy₀ : ContDiff ℝ ∞ y₀ := hf.snd.fst
  have hy₁ : ContDiff ℝ ∞ y₁ := hf.snd.snd
  have hX₀ : NativeHoferCRTestZeroFaces x₀ a b c d := hFace.comp_zero (fun z=>z.1.1) rfl
  have hX₁ : NativeHoferCRTestZeroFaces x₁ a b c d := hFace.comp_zero (fun z=>z.1.2) rfl
  have dX₀ (z e : P) : fderiv ℝ x₀ z e=(fderiv ℝ f z e).1.1 :=
    congrArg (fun A : P→L[ℝ]ℝ=>A e) ((hf.differentiable (by simp) z).hasFDerivAt.fst.fst).fderiv
  have dX₁ (z e : P) : fderiv ℝ x₁ z e=(fderiv ℝ f z e).1.2 :=
    congrArg (fun A : P→L[ℝ]ℝ=>A e) ((hf.differentiable (by simp) z).hasFDerivAt.fst.snd).fderiv
  have dY₀ (z e : P) : fderiv ℝ y₀ z e=(fderiv ℝ f z e).2.1 :=
    congrArg (fun A : P→L[ℝ]ℝ=>A e) ((hf.differentiable (by simp) z).hasFDerivAt.snd.fst).fderiv
  have dY₁ (z e : P) : fderiv ℝ y₁ z e=(fderiv ℝ f z e).2.2 :=
    congrArg (fun A : P→L[ℝ]ℝ=>A e) ((hf.differentiable (by simp) z).hasFDerivAt.snd.snd).fderiv
  let G := nativeHoferCRTestGradientSquare f
  let X : P→ℝ := fun z=>nativeHoferCRTestJacobian x₀ y₀ z+nativeHoferCRTestJacobian x₁ y₁ z
  have hx (z : P) : X z=nativeHoferCRTestCross (fderiv ℝ f z domainS) (fderiv ℝ f z domainT) := by
    simp only [X,nativeHoferCRTestJacobian,dX₀,dX₁,dY₀,dY₁,nativeHoferCRTestCross]
  have ha (z : P) :
      nativeHoferCRTestResidualSquare (fun _=>nativeHoferBoundaryStandardJ) f z=G z-2*X z := by
    rw [hx]
    exact native_hofer_CR_standard_square_expansion _ _
  have iG : Integrable G (nativeHoferCRRectMeasure a b c d) :=
    native_hofer_CR_rectangle_integrable a b c d G (native_hofer_CR_test_gradient_square_continuous f hf).continuousOn
  have iX₀ : Integrable (nativeHoferCRTestJacobian x₀ y₀) (nativeHoferCRRectMeasure a b c d) :=
    native_hofer_CR_rectangle_integrable a b c d _
      (native_hofer_CR_test_scalar_jacobian_continuous x₀ y₀ hx₀ hy₀).continuousOn
  have iX₁ : Integrable (nativeHoferCRTestJacobian x₁ y₁) (nativeHoferCRRectMeasure a b c d) :=
    native_hofer_CR_rectangle_integrable a b c d _
      (native_hofer_CR_test_scalar_jacobian_continuous x₁ y₁ hx₁ hy₁).continuousOn
  have iX : Integrable X (nativeHoferCRRectMeasure a b c d) := iX₀.add iX₁
  have hX : nativeHoferCRRectIntegral a b c d X=0 := by
    change (∫ z, (nativeHoferCRTestJacobian x₀ y₀ z+nativeHoferCRTestJacobian x₁ y₁ z)
      ∂nativeHoferCRRectMeasure a b c d)=0
    rw [integral_add iX₀ iX₁]
    change nativeHoferCRRectIntegral a b c d (nativeHoferCRTestJacobian x₀ y₀)+
      nativeHoferCRRectIntegral a b c d (nativeHoferCRTestJacobian x₁ y₁)=0
    rw [actual_native_hofer_CR_test_jacobian_integral_zero x₀ y₀ hx₀ hy₀ a b c d hab hcd hX₀,
      actual_native_hofer_CR_test_jacobian_integral_zero x₁ y₁ hx₁ hy₁ a b c d hab hcd hX₁,add_zero]
  rw [funext ha]
  unfold nativeHoferCRRectIntegral
  rw [integral_sub iG (iX.const_mul 2),integral_const_mul]
  change (∫ z,G z ∂nativeHoferCRRectMeasure a b c d)-2*nativeHoferCRRectIntegral a b c d X=_
  rw [hX,mul_zero,sub_zero]

#print axioms native_hofer_CR_standard_square_expansion
#print axioms actual_native_hofer_standard_CR_rectangle_energy_identity
end CannasHarness.Smooth.Ch11HoferNativeBoundary
