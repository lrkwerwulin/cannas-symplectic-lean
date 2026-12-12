import CannasHarness.Chapter16LocalTwoFormTransport

/-! Actual native exterior locality and potential transport on TRUE
open domains. No global extension of a manifold chart is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch16OpenPotentialTransport
open Ch16NativeDbarDictionary Ch16RealPotentialNormalization Ch16ConstantLevi
open Ch16PotentialNaturality Ch16LocalExteriorCalculus
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Native exterior differentiation is genuinely local on the original
manifold, proved through its actual inverse chart. -/
theorem exteriorDerivative_eqOn_open {k : ℕ} (A B : Form E M k) {S : Set M}
    (hS : IsOpen S) (hEq : ∀ q ∈ S, A q = B q) (p : M) (hp : p ∈ S) :
    Form.exteriorDerivative A p = Form.exteriorDerivative B p := by
  let c := chartAt E p
  let y := c p
  have hpSource : p ∈ c.source := mem_chart_source E p
  have hy : y ∈ c.target := c.map_source hpSource
  have hci : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm y :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) y hy).contMDiffAt (c.open_target.mem_nhds hy)
  have hBack : c.symm y ∈ S := c.left_inv hpSource ▸ hp
  have hn := hci.continuousAt.preimage_mem_nhds (hS.mem_nhds hBack)
  have hNear : (Form.inChart A p) =ᶠ[𝓝 y] (Form.inChart B p) := by
    filter_upwards [hn] with z hz
    unfold Form.inChart Form.pullback
    rw [hEq (c.symm z) hz]
  have hd : extDerivWithin (Form.inChart A p) c.target y =
      extDerivWithin (Form.inChart B p) c.target y := hNear.extDerivWithin_eq_nhds
  ext vs
  exact congrArg (fun T : E [⋀^Fin (k+1)]→L[ℝ] ℝ =>
    T (fun j => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p (vs j))) hd

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]

/-- Genuine d^c transport on a smooth OPEN chart domain. The chart is
not assumed smooth away from that domain. -/
theorem dComplex_pullback_onOpen (J : AlmostComplexStructure E M) (f : M → C)
    {S : Set M} (hS : IsOpen S) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,C) ∞ f S)
    (hComm : ∀ q ∈ S, ∀ v : TangentSpace 𝓘(ℝ,E) q,
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) f q (J.endomorphism q v) =
        standardJ (E := C) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) f q v))
    (rho : C → ℝ) (hrho : ContDiff ℝ ∞ rho) (q : M) (hq : q ∈ S) :
    dComplex J (rho ∘ f) q =
      Form.pullback f (dComplex (constantJ standardJ standardJ_square) rho) q := by
  have hfAt := (hf q hq).contMDiffAt (hS.mem_nhds hq)
  have hd := mfderiv_comp q (hrho.contMDiff.mdifferentiableAt (by simp))
    (hfAt.mdifferentiableAt (by simp))
  ext vs
  change -(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (rho ∘ f) q) (J.endomorphism q (vs 0)) =
    -(mfderiv 𝓘(ℝ,C) 𝓘(ℝ,ℝ) rho (f q))
      (standardJ (E := C) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) f q (vs 0)))
  rw [hd]
  exact congrArg (fun v => -(mfderiv 𝓘(ℝ,C) 𝓘(ℝ,ℝ) rho (f q)) v) (hComm q hq (vs 0))

/-- Exact native potential equality on an ACTUAL open smooth chart
source, using genuine exterior locality and native exterior naturality. -/
theorem potentialForm_pullback_onOpen (J : AlmostComplexStructure E M) (f : M → C)
    {S : Set M} (hS : IsOpen S) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,C) ∞ f S)
    (hComm : ∀ q ∈ S, ∀ v : TangentSpace 𝓘(ℝ,E) q,
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) f q (J.endomorphism q v) =
        standardJ (E := C) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) f q v))
    (rho : C → ℝ) (hrho : ContDiff ℝ ∞ rho) (q : M) (hq : q ∈ S) :
    potentialForm J (rho ∘ f) q =
      Form.pullback f (potentialForm (constantJ standardJ standardJ_square) rho) q := by
  let K := constantJ (E := C) standardJ standardJ_square
  have hEq := exteriorDerivative_eqOn_open (dComplex J (rho ∘ f))
    (Form.pullback f (dComplex K rho)) hS
    (fun p hp => dComplex_pullback_onOpen J f hS hf hComm rho hrho p hp) q hq
  have hNat := exteriorDerivative_pullback_onOpen f hS hf (dComplex K rho)
    (dComplex_isSmooth K rho hrho.contMDiff) q hq
  unfold potentialForm
  change (1/4 : ℝ) • Form.exteriorDerivative (dComplex J (rho ∘ f)) q =
    ((1/4 : ℝ) • Form.exteriorDerivative (dComplex K rho) (f q)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) f q)
  rw [hEq,hNat]
  ext vs
  rfl

#print axioms exteriorDerivative_eqOn_open
#print axioms dComplex_pullback_onOpen
#print axioms potentialForm_pullback_onOpen
end CannasHarness.Smooth.Ch16OpenPotentialTransport
