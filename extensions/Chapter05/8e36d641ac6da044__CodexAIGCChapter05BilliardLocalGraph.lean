import CannasHarness.CodexAIGCChapter05BilliardGeometry
import CannasHarness.CodexAIGCUnnumbered04CotangentGeneratingMap

/-!
# Actual local billiard generating graph and its area pullback

Cannas da Silva §5.2, printed pp. 31–32, frozen PDF p.39:b005
and p.40:b002,b004–b005,b010–b011. Proves the true marked return
graph and area statement on genuine cotangent chart patches, not a
global annulus map or periodic descent.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set
namespace CannasHarness.Smooth.Ch05Billiard

abbrev RealCotangent := CotangentBundle ℝ ℝ
local notation "Iₓ" => 𝓘(ℝ,ℝ × ℝ)
local notation "Iₚ" => 𝓘(ℝ,Phase)

private theorem phaseCotangent_isManifold : IsManifold Iₚ ∞ RealCotangent := by
  change IsManifold 𝓘(ℝ,ℝ × (ℝ →L[ℝ] ℝ)) ∞ RealCotangent
  rw [modelWithCornersSelf_prod]
  exact Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ,ℝ)) (F := ℝ →L[ℝ] ℝ)
      (E := CotangentFiber ℝ ℝ)

/-- Real arc-length coordinate pair, with the actual covector corresponding to v. -/
def phasePoint (x v : ℝ) : Phase :=
  (x,v • ContinuousLinearMap.id ℝ ℝ)

theorem leftProjection_eq_phasePoint
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (p : ℝ × ℝ) (hp : p ∈ chordDomain χ) :
    generatingLeftProjection (negativeLength χ) p = phasePoint p.1 (outgoingSpeed χ p) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply ContinuousLinearMap.ext
  intro u
  change generatingCoordinateLeft (negativeLength χ) p u = outgoingSpeed χ p * u
  rw [realCovector_apply (generatingCoordinateLeft (negativeLength χ) p) u,
    generatingCoordinateLeft_apply_one χ hχ p.1 p.2 hp, mul_comm]

theorem rightProjection_eq_phasePoint
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (p : ℝ × ℝ) (hp : p ∈ chordDomain χ) :
    generatingRightProjection (negativeLength χ) p = phasePoint p.2 (incomingSpeed χ p) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply ContinuousLinearMap.ext
  intro u
  change (-generatingCoordinateRight (negativeLength χ) p) u = incomingSpeed χ p * u
  rw [realCovector_apply (-generatingCoordinateRight (negativeLength χ) p) u,
    generatingCoordinateRight_neg_apply_one χ hχ p.1 p.2 hp, mul_comm]

theorem phasePoint_mem_phaseStrip_iff (x v : ℝ) :
    phasePoint x v ∈ phaseStrip ↔ -1 < v ∧ v < 1 := by
  change |v*1| < 1 ↔ _
  rw [mul_one, abs_lt]

/-- `dx∧dv` is exactly the canonical coordinate area on this real phase plane. -/
theorem coordinateOmega_eval_real (u v : Phase) :
    generatingCoordinateOmega ℝ ![u,v] = u.1 * v.2 1 - v.1 * u.2 1 := by
  rw [generatingCoordinateOmega_eval, realCovector_apply v.2 u.1,
    realCovector_apply u.2 v.1]

theorem coordinateTheta_eval_real (q u : Phase) :
    generatingCoordinateTheta ℝ q ![u] = q.2 u.1 := rfl

private theorem generatingProjection_smoothAt
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (generatingLeftProjection f) p ∧
      ContDiffAt ℝ ∞ (generatingRightProjection f) p := by
  let cL := (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let cR := (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have HL : ContDiffAt ℝ ∞ (generatingCoordinateLeft f) p :=
    cL.contDiff.contDiffAt.comp p (hf.fderiv_right (by simp))
  have HR : ContDiffAt ℝ ∞ (generatingCoordinateRight f) p :=
    cR.contDiff.contDiffAt.comp p (hf.fderiv_right (by simp))
  exact ⟨contDiffAt_fst.prodMk HL,contDiffAt_snd.prodMk HR.neg⟩

private theorem projection_fst_deriv (L : ℝ × ℝ → Phase) (p u : ℝ × ℝ)
    (hL : DifferentiableAt ℝ L p) :
    (fderiv ℝ (fun z ↦ (L z).1) p) u = (fderiv ℝ L p u).1 := by
  let g := ContinuousLinearMap.fst ℝ ℝ (ℝ →L[ℝ] ℝ)
  have hd := fderiv_comp p g.differentiableAt hL
  rw [g.fderiv] at hd
  exact DFunLike.congr_fun hd u

/-- Pullback along a genuine cotangent chart inverse of a Euclidean
parametrization equals the coordinate pullback of the actual tautological form. -/
theorem native_tautological_on_chart (a : RealCotangent) (S : ℝ × ℝ → Phase)
    (p : ℝ × ℝ) (hS : ContDiffAt ℝ ∞ S p)
    (hp : S p ∈ (chartAt Phase a).target) :
    Form.pullback (E := ℝ × ℝ) (F := Phase)
      ((chartAt Phase a).symm ∘ S) (tautologicalForm (E := ℝ) (M := ℝ)) p =
      (generatingCoordinateTheta ℝ (S p)).compContinuousLinearMap (fderiv ℝ S p) := by
  letI := phaseCotangent_isManifold
  let C := chartAt Phase a
  let θ := tautologicalForm (E := ℝ) (M := ℝ)
  have hc : ContMDiffAt Iₚ Iₚ ∞ C.symm (S p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := Iₚ) a) hp
  have hL := mfderiv_comp (f := S) (g := C.symm) p
    (hc.mdifferentiableAt (by simp)) ((hS.differentiableAt (by simp)).mdifferentiableAt)
  rw [mfderiv_eq_fderiv] at hL
  have hθ := tautologicalForm_inCotangentChart a hp
  change (θ (C.symm (S p))).compContinuousLinearMap (mfderiv Iₚ Iₚ C.symm (S p)) =
    generatingCoordinateTheta ℝ (S p) at hθ
  change (θ (C.symm (S p))).compContinuousLinearMap (mfderiv Iₓ Iₚ (C.symm ∘ S) p) = _
  rw [hL]
  exact congrArg (fun q : Phase [⋀^Fin 1]→L[ℝ] ℝ ↦ q.compContinuousLinearMap (fderiv ℝ S p)) hθ

/-- On the chord graph the difference of the actual tautological pullbacks
is the differential of the negative length, at every tangent vector. -/
theorem chordGraph_actual_tautological_difference (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ)
    (a b : RealCotangent) (p u : ℝ × ℝ) (hp : p ∈ chordDomain χ)
    (hpL : generatingLeftProjection (negativeLength χ) p ∈ (chartAt Phase a).target)
    (hpR : generatingRightProjection (negativeLength χ) p ∈ (chartAt Phase b).target) :
    let L := (chartAt Phase a).symm ∘ generatingLeftProjection (negativeLength χ)
    let R := (chartAt Phase b).symm ∘ generatingRightProjection (negativeLength χ)
    let θ := tautologicalForm (E := ℝ) (M := ℝ)
    Form.eval₁ (Form.pullback (E := ℝ × ℝ) (F := Phase) L θ) p u -
      Form.eval₁ (Form.pullback (E := ℝ × ℝ) (F := Phase) R θ) p u =
      fderiv ℝ (negativeLength χ) p u := by
  let f := negativeLength χ
  have hf : ContDiffAt ℝ ∞ f p := ((ch05NegativeChord_smoothOn χ hχ) p hp).contDiffAt
    ((isOpen_chordDomain χ hχ.continuous).mem_nhds hp)
  obtain ⟨hL,hR⟩ := generatingProjection_smoothAt f p hf
  change Form.eval₁ (Form.pullback (E := ℝ × ℝ) (F := Phase)
      ((chartAt Phase a).symm ∘ generatingLeftProjection f) (tautologicalForm (E := ℝ) (M := ℝ))) p u -
    Form.eval₁ (Form.pullback (E := ℝ × ℝ) (F := Phase)
      ((chartAt Phase b).symm ∘ generatingRightProjection f) (tautologicalForm (E := ℝ) (M := ℝ))) p u = _
  unfold Form.eval₁
  rw [native_tautological_on_chart a _ p hL hpL, native_tautological_on_chart b _ p hR hpR]
  have CL : ((fderiv ℝ (generatingLeftProjection f) p) u).1 = u.1 := by
    rw [← projection_fst_deriv _ p u (hL.differentiableAt (by simp))]
    exact DFunLike.congr_fun fderiv_fst u
  have CR : ((fderiv ℝ (generatingRightProjection f) p) u).1 = u.2 := by
    rw [← projection_fst_deriv _ p u (hR.differentiableAt (by simp))]
    exact DFunLike.congr_fun fderiv_snd u
  have hVec (A : (ℝ × ℝ) →L[ℝ] Phase) :
      A ∘ ![u] = ![A u] := by funext i; fin_cases i; rfl
  change generatingCoordinateTheta ℝ (generatingLeftProjection f p)
      (fderiv ℝ (generatingLeftProjection f) p ∘ ![u]) -
    generatingCoordinateTheta ℝ (generatingRightProjection f p)
      (fderiv ℝ (generatingRightProjection f) p ∘ ![u]) = _
  simp only [hVec, coordinateTheta_eval_real, CL, CR]
  change generatingCoordinateLeft f p u.1 - (-generatingCoordinateRight f p) u.2 = _
  rw [neg_apply, sub_neg_eq_add]
  change (fderiv ℝ f p) (u.1,0) + (fderiv ℝ f p) (0,u.2) = (fderiv ℝ f p) u
  rw [← map_add]
  congr 1
  ext <;> simp

/-- From a specified transverse chord, the physical (v,w) graph is the
graph of a genuine smooth partial homeomorphism preserving the native
canonical area tensor. Both projection phases are strict non-grazing for
all chord parameters in the patch. -/
theorem transverseChord_actual_local_areaMap
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (hu : ∀ s : ℝ, ‖deriv χ s‖ = 1)
    (a b : RealCotangent) (p : ℝ × ℝ) (hp : p ∈ transverseChordDomain χ)
    (hpL : phasePoint p.1 (outgoingSpeed χ p) ∈ (chartAt Phase a).target)
    (hpR : phasePoint p.2 (incomingSpeed χ p) ∈ (chartAt Phase b).target) :
    ∃ P : OpenPartialHomeomorph RealCotangent RealCotangent,
      (chartAt Phase a).symm (phasePoint p.1 (outgoingSpeed χ p)) ∈ P.source ∧
      P ((chartAt Phase a).symm (phasePoint p.1 (outgoingSpeed χ p))) =
        (chartAt Phase b).symm (phasePoint p.2 (incomingSpeed χ p)) ∧
      ContMDiffOn Iₚ Iₚ ∞ P P.source ∧ ContMDiffOn Iₚ Iₚ ∞ P.symm P.target ∧
      (∀ x ∈ P.source, Form.pullback (E := Phase) (F := Phase) P
        (canonicalCotangentForm (E := ℝ) (M := ℝ)) x = canonicalCotangentForm x) ∧
      ∃ A : Set (ℝ × ℝ), IsOpen A ∧ p ∈ A ∧ A ⊆ transverseChordDomain χ ∧
        (∀ z ∈ A, phasePoint z.1 (outgoingSpeed χ z) ∈ phaseStrip ∧
          phasePoint z.2 (incomingSpeed χ z) ∈ phaseStrip) ∧
        ∀ x y : RealCotangent, (x ∈ P.source ∧ y = P x) ↔
          x ∈ (chartAt Phase a).source ∧ y ∈ (chartAt Phase b).source ∧
            ∃ z ∈ A, (chartAt Phase a x, chartAt Phase b y) =
              (phasePoint z.1 (outgoingSpeed χ z), phasePoint z.2 (incomingSpeed χ z)) := by
  let D := transverseChordDomain χ
  let f := negativeLength χ
  have hD : IsOpen D := isOpen_transverseChordDomain χ hχ
  have hsub : D ⊆ chordDomain χ := fun _ h ↦ h.1
  have hf : ContDiffOn ℝ ∞ f D := (ch05NegativeChord_smoothOn χ hχ).mono hsub
  have hLH := leftProjection_eq_phasePoint χ hχ p hp.1
  have hRH := rightProjection_eq_phasePoint χ hχ p hp.1
  obtain ⟨e,he⟩ := mixedHessian_real_equiv_of_transverse χ hχ p.1 p.2 hp.1 hp.2.1 hp.2.2
  obtain ⟨P,hP,hm,hs,hi,hω,A,hAo,hpA,hAD,hG⟩ :=
    generatingCotangentLocalSymplectomorphism_of_smoothOn a b f p hD hp hf e he
      (hLH.symm ▸ hpL) (hRH.symm ▸ hpR)
  refine ⟨P,hLH ▸ hP,?_ ,hs,hi,hω,A,hAo,hpA,hAD,?_ ,?_⟩
  · rwa [← hLH, ← hRH]
  · intro z hz
    have h := left_right_projections_in_phaseStrip χ hχ hu z (hAD hz)
    rwa [leftProjection_eq_phasePoint χ hχ z (hAD hz).1,
      rightProjection_eq_phasePoint χ hχ z (hAD hz).1] at h
  · intro x y
    rw [hG x y]
    constructor
    · rintro ⟨hx,hy,z,hz,heq⟩
      exact ⟨hx,hy,z,hz,heq.trans (Prod.ext
        (leftProjection_eq_phasePoint χ hχ z (hAD hz).1)
        (rightProjection_eq_phasePoint χ hχ z (hAD hz).1))⟩
    · rintro ⟨hx,hy,z,hz,heq⟩
      exact ⟨hx,hy,z,hz,heq.trans (Prod.ext
        (leftProjection_eq_phasePoint χ hχ z (hAD hz).1).symm
        (rightProjection_eq_phasePoint χ hχ z (hAD hz).1).symm)⟩

end CannasHarness.Smooth.Ch05Billiard
