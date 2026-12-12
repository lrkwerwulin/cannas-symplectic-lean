import CannasHarness.Chapter30ActualVectorBandPulledSymplectic
import CannasHarness.Chapter30ActualOriginalTorusDHAbsoluteContinuity
import CannasHarness.Chapter27ActualMomentRankInfinitesimalKernel

/-! Original proper Hamiltonian torus, literal period-one coordinates
and actual regular level form a genuine native product. The pullback
is symplectic and invariant, and both ambient arguments in the
original Hamiltonian law are matched by the true product jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27NativeMomentRegularity
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I E M : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Y" => I→ℝ
local notation "BD" => CircleProductModel I
local notation "G" => I→Circle
local notation "TD" => BD→L[ℝ]ℝ
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)
local notation "ITD" => 𝓘(ℝ,TD)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "K" => ActualNativeRegularLevelModel E Y
local notation "IKY" => ModelWithCorners.prod 𝓘(ℝ,K) IY

/-- The actual period-one infinitesimal circle axis for each of the
given native torus coordinates. -/
def actualBookTorusAxis (i : I) : BD :=
  actualNativePeriodizationJet (Pi.single i (1:ℝ))

/-- Original coordinate derivative with the exact book sign and
period, directly from the genuine native IsMomentMap equation. -/
theorem actual_original_book_torus_moment_coordinate_facts :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction BD G E M) (w : SymplecticForm E M)
      (μ : M→TD), IsMomentMap ψ w μ →
    let f : M→Y := actualBookTorusDualCoordinates ∘ μ
    ContMDiff IE IY ∞ f ∧ (∀ g p, f (ψ.action g p)=f p) ∧
      (∀ (i : I) (p : M) (v : E),
        let B : E→L[ℝ]Y := mfderiv IE IY f p
        (B v) i=Form.eval₂ w.form p (ψ.fundamental (actualBookTorusAxis i) p) v) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ
  let C := actualBookTorusDualCoordinates (I:=I)
  let f : M→Y := C ∘ μ
  have hf : ContMDiff IE IY ∞ f := C.contDiff.contMDiff.comp hμ.smooth
  have hAd (g : G) (x : BD) : adjointAtOne (D:=BD) g x=x := by
    have h : (fun k : G => g*k*g⁻¹)=id := by
      funext k
      simp [mul_assoc]
    unfold adjointAtOne
    rw [h,mfderiv_id]
    rfl
  have hInv (g : G) (p : M) : μ (ψ.action g p)=μ p := by
    apply ContinuousLinearMap.ext
    intro x
    exact (hμ.equivariant g p x).trans (congrArg (μ p) (hAd g⁻¹ x))
  refine ⟨hf,fun g p => congrArg C (hInv g p),?_⟩
  intro i p v
  let J : Y→L[ℝ]ℝ := ContinuousLinearMap.proj i
  let X : BD := actualBookTorusAxis i
  let B : E→L[ℝ]Y := mfderiv IE IY f p
  have hAct : J ∘ f=(fun p => μ p X) := funext fun p =>
    actual_book_torus_dual_coordinates_apply (μ p) i
  have hJ : ContMDiff IY IR ∞ J := J.contDiff.contMDiff
  have hChain := mfderiv_comp_apply p (hJ.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) v
  rw [hAct,mfderiv_eq_fderiv,J.fderiv] at hChain
  change (mfderiv IE IR (fun p => μ p X) p) v=(B v) i at hChain
  exact hChain.symm.trans (hμ.hamiltonian X p v)

variable [CompleteSpace E] [T2Space M]

/-- The period-one original torus indeed has its genuine compact
regular level and whole equivariant native product with the actual
invariant symplectic pullback and Hamiltonian coordinate jets;
no freeness/quotient/hypothetical form or field is supplied. -/
theorem actual_proper_book_torus_band_pulled_hamiltonian :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction BD G E M) (w : SymplecticForm E M) (μ : M→TD)
      (hμ : IsMomentMap ψ w μ), ψ.IsSymplectic w → IsProperMap μ →
    let f : M→Y := actualBookTorusDualCoordinates ∘ μ
    let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
    let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
    ∀ (a : Y) (ha : a∈actualNativeRegularMomentValueSet (E:=E) f),
    let Z := ActualNativeRegularLevel f a
    let hr : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=E) f z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace f hf a hr
    let φ := actualNativeRegularLevel_originalAction f hf a hr ψ hInv
    ∃ (r : ℝ) (hrp : 0<r)
      (e : Diffeomorph IKY IE (Z × actualNativeVectorDomainBall Y r)
        (actualNativeVectorMomentBand f hf.continuous a r) ∞),
      let A := actualNativeVectorDomainBall Y r
      let g : Z×A→M := fun p => (e p:M)
      let σ : Form (K×Y) (Z×A) 2 := Form.pullback g w.form
      (∀ z t, f (g (z,t))=a+(t:Y)) ∧
      (∀ z : Z, g (z,⟨0,Metric.mem_ball_self hrp⟩)=(z:M)) ∧
      (∀ k z t, g (φ.action k z,t)=ψ.action k (g (z,t))) ∧
      σ.IsSymplectic ∧
      (∀ k : G, Form.pullback (actualConstantClockAction (A:=A) φ k) σ=σ) ∧
      ∀ (p : Z×A) (v : K×Y) (i : I),
        Form.eval₂ σ p (φ.fundamental (actualBookTorusAxis i) p.1,0) v=v.2 i := by
  letI := standardCircleProductChartedSpace I
  letI : LieGroup 𝓘(ℝ,BD) ∞ G := standardCircleProductLieGroup I
  letI : MeasurableSpace G := borel _
  letI : BorelSpace G := ⟨rfl⟩
  intro ψ w μ hμ hSymp hProper
  dsimp only
  intro a ha
  let C := actualBookTorusDualCoordinates (I:=I)
  let f : M→Y := C ∘ μ
  let hf : ContMDiff IE IY ∞ f := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
  let hInv : ∀ k p, f (ψ.action k p)=f p := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
  let Z := ActualNativeRegularLevel f a
  let hr : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=E) f z) := fun z => ha z.1 z.2
  letI := actualNativeRegularLevelChartedSpace f hf a hr
  letI := actualNativeRegularLevel_isManifold f hf a hr
  let φ := actualNativeRegularLevel_originalAction f hf a hr ψ hInv
  have hPF : IsProperMap f := C.toHomeomorph.isProperMap.comp hProper
  obtain ⟨r,hrp,e,hM,_hBack,hZero,hEqui⟩ :=
    actual_proper_equivariant_native_regular_moment_band_diffeomorph ψ f hf hPF hInv a ha
  let A := actualNativeVectorDomainBall Y r
  let g : Z×A→M := fun p => (e p:M)
  have hg : ContMDiff IKY IE ∞ g := contMDiff_subtype_val.comp e.contMDiff
  have hEq (k : G) (z : Z) (t : A) : g (φ.action k z,t)=ψ.action k (g (z,t)) := hEqui k z t
  refine ⟨r,hrp,e,hM,hZero,hEq,
    actual_native_vector_band_diffeomorph_symplectic_pullback _ e w,
    fun k => actual_vector_band_pulled_form_invariant g hg ψ φ w hSymp hEq k,?_⟩
  intro p v i
  exact actual_vector_band_pulled_hamiltonian A g hg ψ φ w f hf a hEq hM actualBookTorusAxis
    (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.2 p v i

#print axioms actual_original_book_torus_moment_coordinate_facts
#print axioms actual_proper_book_torus_band_pulled_hamiltonian
end CannasHarness.Smooth.Ch30BookCircle
