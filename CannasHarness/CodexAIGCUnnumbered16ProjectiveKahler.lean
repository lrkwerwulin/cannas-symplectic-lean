import CannasHarness.CodexAIGCUnnumbered16ProjectiveFSDescent

/-! Cannas da Silva, Homework 12 item 4 (PDF105:b007):
the descended form on actual complex projective space is Kähler. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch16ProjectiveKahler

open Ch15ProjectiveCharts Ch16LocalFSKahler Ch16ProjectiveFSDescent Ch16ProjectiveFSTransitions

variable {n : ℕ}
local notation "X" => Ch15Chart n
local notation "P" => CP n
local notation "I" => 𝓘(ℝ, X)
local notation "J" => Ch15Wirtinger.mulI (n := n)

private theorem affine_maximal (i : Fin (n+1)) :
    affinePartialHomeomorph i ∈ IsManifold.maximalAtlas I ∞ P :=
  IsManifold.subset_maximalAtlas ⟨i,rfl⟩

private def affineD (i : Fin (n+1)) (p : P) : X →L[ℝ] X :=
  mfderiv I I (affineCoordinates i) p

private def inverseD (i : Fin (n+1)) (z : X) : X →L[ℝ] X :=
  mfderiv I I (fromAffine i) z

private theorem affineDiff (i : Fin (n+1)) :
    (affinePartialHomeomorph i).MDifferentiable I I :=
  ⟨(contMDiffOn_of_mem_maximalAtlas (affine_maximal i)).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas (affine_maximal i)).mdifferentiableOn (by simp)⟩

private theorem inverseD_affineD (i : Fin (n+1)) (p : P) (hp : p ∈ affineDomain i)
    (v : X) : inverseD i (affineCoordinates i p) (affineD i p v) = v :=
  DFunLike.congr_fun ((affineDiff i).symm_comp_deriv hp) v

private theorem affineD_inverseD (i : Fin (n+1)) (z v : X) :
    affineD i (fromAffine i z) (inverseD i z v) = v :=
  DFunLike.congr_fun ((affineDiff i).comp_symm_deriv (mem_univ z)) v

private theorem transition_derivative (i j : Fin (n+1)) (z : X)
    (hz : z ∈ transitionDomain i j) :
    fderivWithin ℝ (transition i j) (transitionDomain i j) z =
      (affineD j (fromAffine i z)).comp (inverseD i z) := by
  rw [fderivWithin_of_mem_nhds ((projectiveTransitionDomain_isOpen i j).mem_nhds hz),
    ← mfderiv_eq_fderiv]
  exact mfderiv_comp z
    ((contMDiffAt_of_mem_maximalAtlas (affine_maximal j) hz).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas (affine_maximal i) (mem_univ z)).mdifferentiableAt (by simp))

/-- The real derivative of every actual affine transition intertwines multiplication by i. -/
theorem transition_derivative_intertwines (i j : Fin (n+1)) (z : X)
    (hz : z ∈ transitionDomain i j) (v : X) :
    fderivWithin ℝ (transition i j) (transitionDomain i j) z (J v) =
      J (fderivWithin ℝ (transition i j) (transitionDomain i j) z v) :=
  Ch16HolomorphicPullback.fderivWithin_intertwines_mulI
    ((transition_contDiffOn (r := 1) i j z hz).differentiableWithinAt (by simp))
    ((projectiveTransitionDomain_isOpen i j).uniqueDiffWithinAt hz) v

/-- Intrinsic complex multiplication, transported from the preferred genuine affine chart. -/
def projectiveJEndomorphism : TangentEndomorphism X P := fun p =>
  let e := chartAt X p
  let A : X →L[ℝ] X := mfderiv I I e p
  let B : X →L[ℝ] X := mfderiv I I e.symm (e p)
  B.comp ((J).comp A)

/-- Every actual affine chart carries the intrinsic endomorphism to standard multiplication by i. -/
theorem affineD_projectiveJ (i : Fin (n+1)) (p : P) (hp : p ∈ affineDomain i) (v : X) :
    affineD i p (projectiveJEndomorphism p v) = J (affineD i p v) := by
  obtain ⟨j,hj⟩ : chartAt X p ∈ range (affinePartialHomeomorph (n := n)) := chart_mem_atlas X p
  have hpj : p ∈ affineDomain j := by
    have h := mem_chart_source X p
    rw [← hj] at h
    exact h
  let z := affineCoordinates j p
  have hzp : fromAffine j z = p := (affinePartialHomeomorph j).left_inv hpj
  have hz : z ∈ transitionDomain j i := by
    change fromAffine j z ∈ affineDomain i
    rwa [hzp]
  have hD := transition_derivative_intertwines j i z hz (affineD j p v)
  rw [transition_derivative j i z hz, hzp] at hD
  simp only [ContinuousLinearMap.comp_apply] at hD
  change (affineD i p) ((inverseD j (affineCoordinates j p)) (J (affineD j p v))) =
    J ((affineD i p) ((inverseD j (affineCoordinates j p)) (affineD j p v))) at hD
  rw [inverseD_affineD j p hpj] at hD
  unfold projectiveJEndomorphism
  rw [← hj]
  exact hD

/-- The intrinsic projective complex structure is constant in all of the genuine preferred charts. -/
theorem projectiveJ_inChart (p : P) :
    EqOn (TangentEndomorphism.inChart projectiveJEndomorphism p)
      (fun _ => J) (chartAt X p).target := by
  obtain ⟨i,hi⟩ : chartAt X p ∈ range (affinePartialHomeomorph (n := n)) := chart_mem_atlas X p
  intro z _
  unfold TangentEndomorphism.inChart
  rw [← hi]
  ext v
  change affineD i (fromAffine i z) (projectiveJEndomorphism (fromAffine i z) (inverseD i z v)) = J v
  rw [affineD_projectiveJ i _ (show fromAffine i z ∈ affineDomain i from (affinePartialHomeomorph i).map_target (mem_univ z)),
    affineD_inverseD]

/-- Native smooth almost-complex structure on the actual quotient. -/
def projectiveComplexStructure : AlmostComplexStructure X P where
  endomorphism := projectiveJEndomorphism
  square_neg := by
    intro p v
    obtain ⟨i,hi⟩ : chartAt X p ∈ range (affinePartialHomeomorph (n := n)) := chart_mem_atlas X p
    have hp : p ∈ affineDomain i := by
      have h := mem_chart_source X p
      rw [← hi] at h
      exact h
    have hA : Function.Injective (affineD i p) :=
      (show Function.LeftInverse (inverseD i (affineCoordinates i p)) (affineD i p)
        from inverseD_affineD i p hp).injective
    change projectiveJEndomorphism p (projectiveJEndomorphism p (show X from v)) = -(show X from v)
    apply hA
    rw [affineD_projectiveJ i p hp, affineD_projectiveJ i p hp, map_neg]
    exact standardChartJ.square_neg (affineCoordinates i p) (affineD i p v)
  smooth := fun p => contDiffOn_const.congr (projectiveJ_inChart p)

theorem projectiveComplexStructure_integrable : (projectiveComplexStructure (n := n)).IsIntegrable := by
  intro p
  obtain ⟨i,hi⟩ : chartAt X p ∈ range (affinePartialHomeomorph (n := n)) := chart_mem_atlas X p
  have hp : p ∈ affineDomain i := by
    have h := mem_chart_source X p
    rw [← hi] at h
    exact h
  refine ⟨n, affinePartialHomeomorph i, hp, contMDiffOn_of_mem_maximalAtlas (affine_maximal i),
    contMDiffOn_symm_of_mem_maximalAtlas (affine_maximal i), ?_⟩
  exact fun q hq v => affineD_projectiveJ i q hq v

#print axioms transition_derivative_intertwines
#print axioms affineD_projectiveJ
#print axioms projectiveJ_inChart
#print axioms projectiveComplexStructure_integrable

/-- Reading the global form on a tangent pair in any named affine chart. -/
theorem projectiveFSForm_eval_affine (i : Fin (n+1)) (p : P) (hp : p ∈ affineDomain i)
    (u v : X) :
    Form.eval₂ projectiveFSForm p u v =
      localFSRealForm (affineCoordinates i p) ![affineD i p u, affineD i p v] := by
  let z := affineCoordinates i p
  have hpz : fromAffine i z = p := (affinePartialHomeomorph i).left_inv hp
  have h := congrFun (projectiveFSForm_pullback_affine i) z
  change (projectiveFSForm (fromAffine i z)).compContinuousLinearMap (inverseD i z) =
    localFSRealForm z at h
  rw [show z = affineCoordinates i p from rfl, hpz] at h
  have h' := congrArg (fun a : X [⋀^Fin 2]→L[ℝ] ℝ => a ![affineD i p u, affineD i p v]) h
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h'
  change (show X [⋀^Fin 2]→L[ℝ] ℝ from projectiveFSForm p)
    (inverseD i (affineCoordinates i p) ∘ ![affineD i p u, affineD i p v]) = _ at h'
  rw [show inverseD i (affineCoordinates i p) ∘ ![affineD i p u, affineD i p v] = ![u,v] by
      funext k
      fin_cases k
      · exact inverseD_affineD i p hp u
      · exact inverseD_affineD i p hp v] at h'
  exact h'

private def transportedBilin (i : Fin (n+1)) (p : P) : LinearMap.BilinForm ℝ X :=
  LinearMap.mk₂ ℝ
    (fun u v => fsBilin (affineCoordinates i p) (affineD i p u) (affineD i p v))
    (by intro u v w; rw [map_add, map_add]; rfl)
    (by intro c u v; rw [map_smul, map_smul]; rfl)
    (by intro u v w; rw [map_add, map_add])
    (by intro c u v; rw [map_smul, map_smul])

private theorem transportedBilin_compat (i : Fin (n+1)) (p : P) (hp : p ∈ affineDomain i)
    (u v : X) :
    transportedBilin i p u v = Form.eval₂ projectiveFSForm p u (projectiveJEndomorphism p v) := by
  change fsBilin (affineCoordinates i p) (affineD i p u) (affineD i p v) = _
  rw [fsBilin_compat, projectiveFSForm_eval_affine i p hp u (show X from projectiveJEndomorphism p v),
    affineD_projectiveJ i p hp v]

private theorem exists_affine (p : P) : ∃ i : Fin (n+1), p ∈ affineDomain i := by
  obtain ⟨i,hi⟩ : chartAt X p ∈ range (affinePartialHomeomorph (n := n)) := chart_mem_atlas X p
  have hp := mem_chart_source X p
  rw [← hi] at hp
  exact ⟨i,hp⟩

private def projectiveFSMetric : RiemannianMetric X P := fun p =>
  let i := (exists_affine p).choose
  let hp := (exists_affine p).choose_spec
  { bilinear := transportedBilin i p
    symmetric := by
      intro u v
      exact ((localFSSmoothMetric (n := n)).metric (affineCoordinates i p)).symmetric
        (affineD i p u) (affineD i p v)
    positive := by
      intro u hu
      have hA : Function.Injective (affineD i p) :=
        (show Function.LeftInverse (inverseD i (affineCoordinates i p)) (affineD i p)
          from inverseD_affineD i p hp).injective
      have hAu : affineD i p u ≠ 0 := fun hh => hu (hA (hh.trans (map_zero _).symm))
      exact ((localFSSmoothMetric (n := n)).metric (affineCoordinates i p)).positive
        (affineD i p u) hAu }

private theorem projectiveFSMetric_compat (p : P) (u v : X) :
    (projectiveFSMetric p).bilinear u v =
      Form.eval₂ projectiveFSForm p u (projectiveJEndomorphism p v) :=
  transportedBilin_compat (exists_affine p).choose p (exists_affine p).choose_spec u v

private theorem projectiveFSMetric_chart (i : Fin (n+1)) (p : P) (hp : p ∈ affineDomain i)
    (u v : X) :
    (projectiveFSMetric p).bilinear u v =
      fsBilin (affineCoordinates i p) (affineD i p u) (affineD i p v) :=
  (projectiveFSMetric_compat p u v).trans (transportedBilin_compat i p hp u v).symm

private theorem affineD_smooth_section (i : Fin (n+1)) (V : SmoothVectorField X P) :
    ContMDiffOn I I ∞ (fun p : P => affineD i p (V.atPoint p)) (affineDomain i) := by
  have hA : ContMDiffOn I I ∞ (affineCoordinates i) (affineDomain i) :=
    contMDiffOn_of_mem_maximalAtlas (affine_maximal i)
  have hT := hA.contMDiffOn_tangentMapWithin (m := ∞)
    (by exact le_rfl) ((affineDomain_isOpen i).uniqueMDiffOn)
  have hS : ContMDiffOn I (I).tangent ∞ (fun p : P => (⟨p,V.atPoint p⟩ : TangentBundle I P))
      (affineDomain i) := V.smooth.contMDiffOn
  have hTS := hT.comp hS (fun _ hp => hp)
  have hπ : ContMDiff (I).tangent I ∞ (fun z : TangentBundle I X => z.2) :=
    contMDiff_snd_tangentBundle_modelSpace X I
  have h := hπ.comp_contMDiffOn hTS
  apply h.congr
  intro p hp
  change affineD i p (V.atPoint p) =
    mfderivWithin I I (affineCoordinates i) (affineDomain i) p (V.atPoint p)
  rw [mfderivWithin_of_mem_nhds ((affineDomain_isOpen i).mem_nhds hp)]
  rfl

open Ch16LocalFSPositivity Ch16FubiniStudyOverlap
local notation "IP(" u "," v ")" => inner ℂ u v

private theorem fsDiagonal_contDiff :
    ContDiff ℝ ∞ (fun zu : X × X => fsBilin zu.1 zu.2 zu.2) := by
  have hN : ContDiff ℝ ∞ (fun zu : X × X => ‖zu.2‖^2) := contDiff_snd.norm_sq ℂ
  have hI : ContDiff ℝ ∞ (fun zu : X × X => IP(zu.1,zu.2)) := contDiff_fst.inner ℂ contDiff_snd
  have hNI : ContDiff ℝ ∞ (fun zu : X × X => ‖IP(zu.1,zu.2)‖^2) := hI.norm_sq ℂ
  have hd : ContDiff ℝ ∞ (fun zu : X × X => den zu.1) :=
    ((contDiff_norm_sq ℂ).add contDiff_const).comp contDiff_fst
  have hVal : ContDiff ℝ ∞ (fun zu : X × X => ‖zu.2‖^2 / den zu.1 -
      ‖IP(zu.1,zu.2)‖^2 / (den zu.1)^2) :=
    (hN.div hd (fun z => (den_pos z.1).ne')).sub
      (hNI.div (hd.pow 2) (fun z => pow_ne_zero 2 (den_pos z.1).ne'))
  have hEq : (fun zu : X × X => fsBilin zu.1 zu.2 zu.2) =
      (fun zu : X × X => ‖zu.2‖^2 / den zu.1 - ‖IP(zu.1,zu.2)‖^2 / (den zu.1)^2) := by
    funext zu
    rw [fsBilin_compat]
    change (localFSForm zu.1 ![zu.2,J zu.2]).re = _
    rw [localFSForm_diagonal, Complex.ofReal_re]
  rwa [hEq]

/-- Native globally smooth metric given by the same Hermitian form in every affine chart. -/
def projectiveFSSmoothMetric : SmoothRiemannianMetric X P where
  metric := projectiveFSMetric
  smooth := by
    intro V p
    obtain ⟨i,hi⟩ := exists_affine p
    have ha : ContMDiffOn I I ∞ (affineCoordinates i) (affineDomain i) :=
      contMDiffOn_of_mem_maximalAtlas (affine_maximal i)
    have h := fsDiagonal_contDiff.contMDiff.comp_contMDiffOn
      (ha.prodMk_space (affineD_smooth_section i V))
    have h' := h.congr (fun q hq => projectiveFSMetric_chart i q hq (V.atPoint q) (V.atPoint q))
    exact h'.contMDiffAt ((affineDomain_isOpen i).mem_nhds hi)

/-- Homework 12 #4: the genuine global Fubini--Study form is Kähler for the
complex structure of the same homogeneous-quotient projective atlas. -/
theorem projectiveFSSymplecticForm_isKahler :
    IsKahler (projectiveComplexStructure (n := n)) projectiveFSSymplecticForm :=
  ⟨projectiveComplexStructure_integrable, projectiveFSSmoothMetric,
    fun p u v => projectiveFSMetric_compat p u v⟩

#print axioms projectiveFSForm_eval_affine
#print axioms projectiveFSSmoothMetric
#print axioms projectiveFSSymplecticForm_isKahler

end CannasHarness.Smooth.Ch16ProjectiveKahler
