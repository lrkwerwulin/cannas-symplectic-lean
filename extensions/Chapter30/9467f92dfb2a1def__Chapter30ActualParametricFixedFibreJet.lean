import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Take the true tangent map of a jointly smooth ambient family
with zero velocity in the parameter slot. Read the resulting tangent
vector in the original tangent trivialization around the marked base.
This gives an ambient smooth extension on an actual open containing
all fixing parameters; the fixing-parameter space itself need not
have an assumed differentiable structure. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

noncomputable section
open Set Function Topology TopologicalSpace Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFixedFibreJet

variable {P M D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace D P] [IsManifold 𝓘(ℝ,D) ∞ P]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IP" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle IM M
local notation "TP" => TangentBundle IP P

/-- The actual realization of a fixed, genuine native tangent fibre
as a smooth map into the original tangent total space. -/
theorem actual_fixedFibreInsertion_contMDiff (p : M) :
    ContMDiff IM (ModelWithCorners.prod IM IM) ∞ (fun v : E ↦ (⟨p,v⟩ : TM)) := by
  let e := trivializationAt E (TangentSpace IM) p
  let B : E ≃L[ℝ] E := e.continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace IM) p)
  have hB : ContMDiff IM IM ∞ (B : E→E) := B.toContinuousLinearMap.contDiff.contMDiff
  intro x
  apply Bundle.contMDiffAt_totalSpace.mpr
  exact ⟨contMDiffAt_const,hB x⟩

/-- No mathematical parameter velocity is inserted into the spatial
fibre jet. This is the actual product-tangent equivalence. -/
def actualParametricFibreInsertion (p : M) (q : P×E) :
    TangentBundle (ModelWithCorners.prod IP IM) (P×M) :=
  (equivTangentBundleProd IP P IM M).symm
    (Bundle.zeroSection D (TangentSpace IP) q.1,(⟨p,q.2⟩ : TM))

theorem actual_parametricFibreInsertion_contMDiff (p : M) :
    ContMDiff (ModelWithCorners.prod IP IM) ((ModelWithCorners.prod IP IM).tangent) ∞
      (actualParametricFibreInsertion (P:=P) (D:=D) (E:=E) p) := by
  let l : P×E→TP := fun q ↦ Bundle.zeroSection D (TangentSpace IP) q.1
  let r : P×E→TM := fun q ↦ ⟨p,q.2⟩
  have hl : ContMDiff (ModelWithCorners.prod IP IM) (ModelWithCorners.prod IP IP) ∞ l :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace IP)).comp contMDiff_fst
  have hr : ContMDiff (ModelWithCorners.prod IP IM) (ModelWithCorners.prod IM IM) ∞ r :=
    (actual_fixedFibreInsertion_contMDiff (E:=E) p).comp contMDiff_snd
  have he : ContMDiff ((IP).tangent.prod (IM).tangent) ((ModelWithCorners.prod IP IM).tangent) ∞
      (equivTangentBundleProd IP P IM M).symm :=
    contMDiff_equivTangentBundleProd_symm (I:=IP) (I':=IM) (M:=P) (M':=M)
  exact he.comp (hl.prodMk hr)

def actualParametricFibreJetLift (φ : P×M→M) (p : M) (q : P×E) : TM :=
  tangentMap (ModelWithCorners.prod IP IM) IM φ (actualParametricFibreInsertion (D:=D) (E:=E) p q)

theorem actual_parametricFibreJetLift_contMDiff (φ : P×M→M)
    (hφ : ContMDiff (ModelWithCorners.prod IP IM) IM ∞ φ) (p : M) :
    ContMDiff (ModelWithCorners.prod IP IM) (ModelWithCorners.prod IM IM) ∞ (actualParametricFibreJetLift (D:=D) (E:=E) φ p) :=
  (hφ.contMDiff_tangentMap (by simp)).comp (actual_parametricFibreInsertion_contMDiff (P:=P) (D:=D) (E:=E) p)

omit [IsManifold 𝓘(ℝ,D) ∞ P] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_parametricFibreJetLift_fibre (φ : P×M→M)
    (hφ : ContMDiff (ModelWithCorners.prod IP IM) IM ∞ φ) (p : M) (g : P) (v : E) :
    (actualParametricFibreJetLift (D:=D) (E:=E) φ p (g,v)).2 =
      (mfderiv IM IM (fun x : M ↦ φ (g,x)) p : E→L[ℝ]E) v := by
  let i : M→P×M := fun x ↦ (g,x)
  have hi : ContMDiff IM (ModelWithCorners.prod IP IM) ∞ i := contMDiff_const.prodMk contMDiff_id
  have hc := mfderiv_comp p (hφ.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  change (mfderiv IM IM (φ ∘ i) p : E→L[ℝ]E) =
    (mfderiv (ModelWithCorners.prod IP IM) IM φ (g,p) : (D×E)→L[ℝ]E).comp (mfderiv IM (ModelWithCorners.prod IP IM) i p) at hc
  rw [show (mfderiv IM (ModelWithCorners.prod IP IM) i p : E→L[ℝ](D×E)) = ContinuousLinearMap.inr ℝ D E
    from mfderiv_prod_right] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The ambient **open** where the true target fibre lies in the
original preferred trivialization of the marked point. -/
def actualParametricFibreJetWindow (φ : P×M→M) (p : M) : Set (P×E) :=
  (fun q : P×E ↦ φ (q.1,p)) ⁻¹' (trivializationAt E (TangentSpace IM) p).baseSet

omit [IsManifold 𝓘(ℝ,D) ∞ P] in
theorem actual_parametricFibreJetWindow_open (φ : P×M→M)
    (hφ : ContMDiff (ModelWithCorners.prod IP IM) IM ∞ φ) (p : M) :
    IsOpen (actualParametricFibreJetWindow (E:=E) φ p) :=
  (trivializationAt E (TangentSpace IM) p).open_baseSet.preimage
    (hφ.continuous.comp (continuous_fst.prodMk continuous_const))

omit [TopologicalSpace P] in
theorem actual_parametricFibreJetWindow_of_fixed (φ : P×M→M) (p : M) (g : P) (v : E)
    (hfix : φ (g,p) = p) : (g,v) ∈ actualParametricFibreJetWindow (E:=E) φ p := by
  change φ (g,p) ∈ (trivializationAt E (TangentSpace IM) p).baseSet
  rw [hfix]
  exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace IM) p

/-- Read in the target trivialization, then invert its actual
fibre map at p, so that the extension uses the literal native jet
at each fixing parameter, not a conjugate of that jet. -/
def actualParametricFibreJetExtension (φ : P×M→M) (p : M) (q : P×E) : E :=
  let e := trivializationAt E (TangentSpace IM) p
  let B : E ≃L[ℝ] E := e.continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace IM) p)
  B.symm (e (actualParametricFibreJetLift (D:=D) (E:=E) φ p q)).2

theorem actual_parametricFibreJetExtension_contMDiffOn (φ : P×M→M)
    (hφ : ContMDiff (ModelWithCorners.prod IP IM) IM ∞ φ) (p : M) :
    ContMDiffOn (ModelWithCorners.prod IP IM) IM ∞ (actualParametricFibreJetExtension (D:=D) (E:=E) φ p)
      (actualParametricFibreJetWindow (E:=E) φ p) := by
  let e := trivializationAt E (TangentSpace IM) p
  let B : E ≃L[ℝ] E := e.continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace IM) p)
  have hM : MapsTo (actualParametricFibreJetLift (D:=D) (E:=E) φ p) (actualParametricFibreJetWindow (E:=E) φ p) e.source :=
    fun q hx ↦ e.mem_source.mpr (show φ (q.1,p) ∈ e.baseSet from hx)
  have hl := actual_parametricFibreJetLift_contMDiff φ hφ p
  have hF : ContMDiffOn (ModelWithCorners.prod IP IM) IM ∞ (fun q ↦ (e (actualParametricFibreJetLift (D:=D) (E:=E) φ p q)).2)
      (actualParametricFibreJetWindow (E:=E) φ p) :=
    ((Bundle.Trivialization.contMDiffOn_iff hM).mp hl.contMDiffOn).2
  have hB : ContMDiff IM IM ∞ (B.symm : E→E) := B.symm.toContinuousLinearMap.contDiff.contMDiff
  exact hB.comp_contMDiffOn hF

omit [IsManifold IP ∞ P] in
theorem actual_parametricFibreJetExtension_eq_fixed (φ : P×M→M)
    (hφ : ContMDiff (ModelWithCorners.prod IP IM) IM ∞ φ) (p : M) (g : P) (v : E)
    (hfix : φ (g,p) = p) :
    actualParametricFibreJetExtension (D:=D) (E:=E) φ p (g,v) =
      (mfderiv IM IM (fun x : M ↦ φ (g,x)) p : E→L[ℝ]E) v := by
  let J : E := (mfderiv IM IM (fun x : M ↦ φ (g,x)) p : E→L[ℝ]E) v
  have hL : actualParametricFibreJetLift (D:=D) (E:=E) φ p (g,v) = (⟨p,J⟩ : TM) :=
    congrArg₂ (fun (x : M) (w : E) ↦ (⟨x,w⟩ : TM)) hfix
      (actual_parametricFibreJetLift_fibre φ hφ p g v)
  unfold actualParametricFibreJetExtension
  rw [hL]
  exact ContinuousLinearEquiv.symm_apply_apply _ J

/-- Restrict to the **actual** fixing parameter space. It needs
only its true topology and a continuous inclusion into the original
smooth parameter space, no chosen manifold atlas. -/
theorem actual_fixedParametricFibreJet_continuous {K : Type*} [TopologicalSpace K]
    (φ : P×M→M) (hφ : ContMDiff (ModelWithCorners.prod IP IM) IM ∞ φ) (p : M)
    (i : K→P) (hi : Continuous i) (hfix : ∀ k,φ (i k,p)=p) :
    Continuous (fun q : K×E ↦ (mfderiv IM IM (fun x : M ↦ φ (i q.1,x)) p : E→L[ℝ]E) q.2) := by
  let j : K×E→P×E := fun q ↦ (i q.1,q.2)
  have hj : Continuous j := (hi.comp continuous_fst).prodMk continuous_snd
  have hC := (actual_parametricFibreJetExtension_contMDiffOn φ hφ p).continuousOn.comp_continuous hj
    (fun q ↦ actual_parametricFibreJetWindow_of_fixed (E:=E) φ p (i q.1) q.2 (hfix q.1))
  convert hC using 1
  funext q
  exact (actual_parametricFibreJetExtension_eq_fixed φ hφ p (i q.1) q.2 (hfix q.1)).symm

/-- If the fixing parameters themselves have a given genuine smooth
inclusion, the same native fibre map is genuinely jointly smooth.
This does not put an extra atlas on an arbitrary closed subgroup. -/
theorem actual_fixedParametricFibreJet_contMDiff
    {K V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace K] [ChartedSpace V K]
    (φ : P×M→M) (hφ : ContMDiff (ModelWithCorners.prod IP IM) IM ∞ φ) (p : M)
    (i : K→P) (hi : ContMDiff 𝓘(ℝ,V) IP ∞ i) (hfix : ∀ k,φ (i k,p)=p) :
    ContMDiff (𝓘(ℝ,V).prod IM) IM ∞
       (fun q : K×E ↦ (mfderiv IM IM (fun x : M ↦ φ (i q.1,x)) p : E→L[ℝ]E) q.2) := by
  let j : K×E→P×E := fun q ↦ (i q.1,q.2)
  have hj : ContMDiff (𝓘(ℝ,V).prod IM) (ModelWithCorners.prod IP IM) ∞ j := (hi.comp contMDiff_fst).prodMk contMDiff_snd
  have hC := (actual_parametricFibreJetExtension_contMDiffOn φ hφ p).comp_contMDiff hj
    (fun q ↦ actual_parametricFibreJetWindow_of_fixed (E:=E) φ p (i q.1) q.2 (hfix q.1))
  convert hC using 1
  funext q
  exact (actual_parametricFibreJetExtension_eq_fixed φ hφ p (i q.1) q.2 (hfix q.1)).symm

#print axioms actual_parametricFibreJetWindow_open
#print axioms actual_parametricFibreJetExtension_contMDiffOn
#print axioms actual_parametricFibreJetExtension_eq_fixed
#print axioms actual_fixedParametricFibreJet_continuous
#print axioms actual_fixedParametricFibreJet_contMDiff
end CannasHarness.Smooth.Ch30ActualFixedFibreJet
