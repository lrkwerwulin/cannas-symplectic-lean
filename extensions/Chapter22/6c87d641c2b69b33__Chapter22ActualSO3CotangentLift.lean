import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Cannas da Silva §22.4, printed p. 137, PDF 145 b009.
The simultaneous SO(3) rotation is the literal native cotangent lift,
not just a linear map preserving the Euclidean phase two-form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Filter Function Matrix
open scoped ContDiff Manifold Topology Matrix BigOperators
namespace CannasHarness.Chapter22ActualSO3CotangentLift

abbrev Position := EuclideanSpace ℝ (Fin 3)
abbrev Cov := Position →L[ℝ] ℝ
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev Phase := Position × Position
local notation "IB" => (𝓘(ℝ,Position))
local notation "ID" => (𝓘(ℝ,Cov))
local notation "IT" => (ModelWithCorners.prod IB ID)
local notation "IC" => (𝓘(ℝ,Position × Cov))

/-- The actual native continuous dual fiber of the tangent manifold. -/
abbrev CotFiber (x : Position) :=
  TangentSpace IB x →L[ℝ] Bundle.Trivial Position ℝ x

abbrev NativeCotangent := Bundle.TotalSpace Cov CotFiber

def cotPack (q : Position × Cov) : NativeCotangent := ⟨q.1,q.2⟩
def cotCoords (q : NativeCotangent) : Position × Cov := (q.proj,q.snd)

@[simp] theorem cotCoords_pack (q : Position × Cov) : cotCoords (cotPack q) = q := rfl
@[simp] theorem cotPack_coords (q : NativeCotangent) : cotPack (cotCoords q) = q := rfl

/-- Every chosen Hom chart really is the displayed coordinate map. The
base model and tangent transition are the actual smooth vector-space ones. -/
theorem nativeCotangent_trivialization_coordinates (a : Position) (q : NativeCotangent) :
    trivializationAt Cov CotFiber a q = cotCoords q := by
  rw [hom_trivializationAt_apply]
  apply Prod.ext
  · rfl
  · change ContinuousLinearMap.inCoordinates Position (TangentSpace IB) ℝ
      (Bundle.Trivial Position ℝ) a q.proj a q.proj q.snd = _
    rw [ContinuousLinearMap.inCoordinates,TangentBundle.symmL_model_space]
    change ((Bundle.Trivial.trivialization Position ℝ).continuousLinearMapAt ℝ q.proj).comp
      (q.snd.comp (ContinuousLinearMap.id ℝ Position)) = _
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization,ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
    rfl

theorem cotPack_smooth : ContMDiff IC IT ∞ cotPack := by
  intro x
  apply Bundle.contMDiffAt_totalSpace.mpr
  constructor
  · exact contDiff_fst.contMDiff.contMDiffAt
  · have h (t : Position × Cov) :
        (trivializationAt Cov CotFiber (cotPack x).proj (cotPack t)).2 = t.2 :=
      congrArg Prod.snd (nativeCotangent_trivialization_coordinates (cotPack x).proj (cotPack t))
    simp only [h]
    exact contDiff_snd.contMDiff.contMDiffAt

theorem cotCoords_smooth : ContMDiff IT IC ∞ cotCoords := by
  intro x
  obtain ⟨h₁,h₂⟩ := Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id : ContMDiffAt IT IT ∞ id x)
  have h (q : NativeCotangent) :
      (trivializationAt Cov CotFiber x.proj q).2 = (cotCoords q).2 :=
    congrArg Prod.snd (nativeCotangent_trivialization_coordinates x.proj q)
  simp only [id_eq,h] at h₂
  exact h₁.prodMk_space h₂

/-- Actual matrix-vector multiplication in the original orientation. -/
def rotationCLM (g : SO3) : Position →L[ℝ] Position :=
  (Matrix.toEuclideanLin g.val).toContinuousLinearMap

theorem rotation_coordinates (g : SO3) (x : Position) :
    rotationCLM g x = WithLp.toLp 2 (g.val *ᵥ x.ofLp) := rfl

private theorem rotation_one (x : Position) : rotationCLM 1 x = x := by
  change WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp) = x
  rw [one_mulVec]

private theorem rotation_mul (g h : SO3) (x : Position) :
    rotationCLM (g*h) x = rotationCLM g (rotationCLM h x) := by
  change WithLp.toLp 2 ((g.val*h.val) *ᵥ x.ofLp) =
    WithLp.toLp 2 (g.val *ᵥ (h.val *ᵥ x.ofLp))
  rw [mulVec_mulVec]

private theorem rotation_inverse_left (g : SO3) (x : Position) :
    rotationCLM g⁻¹ (rotationCLM g x) = x := by
  rw [← rotation_mul,inv_mul_cancel,rotation_one]

private theorem rotation_inverse_right (g : SO3) (x : Position) :
    rotationCLM g (rotationCLM g⁻¹ x) = x := by
  rw [← rotation_mul,mul_inv_cancel,rotation_one]

def rotationDiffeomorph (g : SO3) : Position ≃ₘ⟮IB,IB⟯ Position where
  toFun := rotationCLM g
  invFun := rotationCLM g⁻¹
  left_inv := rotation_inverse_left g
  right_inv := rotation_inverse_right g
  contMDiff_toFun := (rotationCLM g).contDiff.contMDiff
  contMDiff_invFun := (rotationCLM g⁻¹).contDiff.contMDiff

private theorem rotation_inner (g : SO3) (u v : Position) :
    inner ℝ (rotationCLM g u) (rotationCLM g v) = inner ℝ u v := by
  have horth : g.valᵀ * g.val = 1 :=
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.property).1
  have hdot : (g.val *ᵥ u.ofLp) ⬝ᵥ (g.val *ᵥ v.ofLp) = u.ofLp ⬝ᵥ v.ofLp := by
    rw [dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,horth,vecMul_one]
  simpa only [PiLp.inner_apply,dotProduct,RCLike.inner_apply',RCLike.conj_to_real,rotation_coordinates,
    WithLp.ofLp_toLp] using hdot

def rieszCovector (y : Position) : Cov := innerSL ℝ y

def rieszVector (ξ : Cov) : Position :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ ξ (EuclideanSpace.basisFun (Fin 3) ℝ i))

theorem rieszVector_covector (y : Position) : rieszVector (rieszCovector y) = y := by
  ext i
  exact EuclideanSpace.inner_basisFun_real (Fin 3) y i

theorem rieszCovector_vector (ξ : Cov) : rieszCovector (rieszVector ξ) = ξ := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  change inner ℝ (rieszVector ξ) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
    ξ (EuclideanSpace.basisFun (Fin 3) ℝ i)
  rw [EuclideanSpace.inner_basisFun_real]
  rfl

/-- The literal fiber dual of the inverse base derivative is exactly the
metric dual of the simultaneously rotated momentum vector. -/
theorem riesz_rotates_as_inverse_derivative (g : SO3) (x y : Position) :
    (rieszCovector y).comp (mfderiv IB IB (rotationDiffeomorph g).symm (rotationCLM g x)) =
      rieszCovector (rotationCLM g y) := by
  change (rieszCovector y).comp (mfderiv IB IB (rotationCLM g⁻¹) (rotationCLM g x)) = _
  rw [(rotationCLM g⁻¹).mfderiv_eq]
  ext z
  change inner ℝ y (rotationCLM g⁻¹ z) = inner ℝ (rotationCLM g y) z
  exact (rotation_inner g y (rotationCLM g⁻¹ z)).symm.trans
    (congrArg (inner ℝ (rotationCLM g y)) (rotation_inverse_right g z))

/-- Native cotangent lift, by precomposition with the actual derivative
of the inverse base diffeomorphism at the actual rotated base point. -/
def nativeCotangentRotation (g : SO3) (q : NativeCotangent) : NativeCotangent :=
  ⟨rotationDiffeomorph g q.proj,
    q.snd.comp (mfderiv IB IB (rotationDiffeomorph g).symm (rotationDiffeomorph g q.proj))⟩

def phaseRieszPack (p : Phase) : NativeCotangent := cotPack (p.1,rieszCovector p.2)
def phaseRieszUnpack (q : NativeCotangent) : Phase := (q.proj,rieszVector q.snd)

/-- Riesz identification here applies to all actual cotangent vectors,
not just one chosen family of simple covectors. -/
def phaseRieszEquiv : Phase ≃ NativeCotangent where
  toFun := phaseRieszPack
  invFun := phaseRieszUnpack
  left_inv p := Prod.ext rfl (rieszVector_covector p.2)
  right_inv q := by
    change cotPack (q.proj,rieszCovector (rieszVector q.snd)) = q
    rw [rieszCovector_vector]
    exact cotPack_coords q

theorem nativeCotangentRotation_Riesz_square (g : SO3) (p : Phase) :
    nativeCotangentRotation g (phaseRieszPack p) =
      phaseRieszPack (rotationCLM g p.1, rotationCLM g p.2) := by
  change cotPack (rotationCLM g p.1, (rieszCovector p.2).comp
      (mfderiv IB IB (rotationDiffeomorph g).symm (rotationCLM g p.1))) =
    cotPack (rotationCLM g p.1, rieszCovector (rotationCLM g p.2))
  rw [riesz_rotates_as_inverse_derivative]

private def cotangentRotationCoordinatesCLM (g : SO3) : (Position × Cov) →L[ℝ] (Position × Cov) :=
  ((rotationCLM g).comp (ContinuousLinearMap.fst ℝ Position Cov)).prod
    (((ContinuousLinearMap.compL ℝ Position Position ℝ).flip (rotationCLM g⁻¹)).comp
      (ContinuousLinearMap.snd ℝ Position Cov))

theorem nativeCotangentRotation_coordinates (g : SO3) (q : NativeCotangent) :
    nativeCotangentRotation g q = cotPack (cotangentRotationCoordinatesCLM g (cotCoords q)) := by
  change cotPack (rotationCLM g q.proj,
    q.snd.comp (mfderiv IB IB (rotationCLM g⁻¹) (rotationCLM g q.proj))) = _
  rw [(rotationCLM g⁻¹).mfderiv_eq]
  rfl

theorem nativeCotangentRotation_smooth (g : SO3) :
    ContMDiff IT IT ∞ (nativeCotangentRotation g) := by
  have h : nativeCotangentRotation g =
      cotPack ∘ cotangentRotationCoordinatesCLM g ∘ cotCoords :=
    funext (nativeCotangentRotation_coordinates g)
  rw [h]
  exact cotPack_smooth.comp ((cotangentRotationCoordinatesCLM g).contDiff.contMDiff.comp cotCoords_smooth)

def cotProj (q : NativeCotangent) : Position := q.proj

theorem cotProj_smooth : ContMDiff IT IB ∞ cotProj :=
  Bundle.contMDiff_proj CotFiber

/-- Global tautological native covector at q, literally q applied
after the actual manifold derivative of the bundle projection. -/
def nativeTautological (q : NativeCotangent) : TangentSpace IT q →L[ℝ] ℝ :=
  q.snd.comp (mfderiv IT IB cotProj q)

def nativeTautologicalRotationPullback (g : SO3) (q : NativeCotangent) :
    TangentSpace IT q →L[ℝ] ℝ :=
  (nativeTautological (nativeCotangentRotation g q)).comp
    (mfderiv IT IT (nativeCotangentRotation g) q)

/-- Native global equality of tautological one-forms under actual
pullback, proved from the bundle projection square by the manifold
chain rule. No substitution of phase-space two-form preservation. -/
theorem nativeCotangentRotation_preserves_tautological (g : SO3) :
    nativeTautologicalRotationPullback g = nativeTautological := by
  funext q
  let F := nativeCotangentRotation g
  have hdF : MDifferentiableAt IT IT F q :=
    (nativeCotangentRotation_smooth g q).mdifferentiableAt (by simp)
  have hProj₁ : MDifferentiableAt IT IB cotProj (F q) :=
    (cotProj_smooth (F q)).mdifferentiableAt (by simp)
  have hProj₀ : MDifferentiableAt IT IB cotProj q :=
    (cotProj_smooth q).mdifferentiableAt (by simp)
  have hchain :
      (mfderiv IT IB cotProj (F q)).comp (mfderiv IT IT F q) =
        (rotationCLM g).comp (mfderiv IT IB cotProj q) := by
    calc
      _ = mfderiv IT IB (cotProj ∘ F) q := (mfderiv_comp q hProj₁ hdF).symm
      _ = mfderiv IT IB (rotationCLM g ∘ cotProj) q := rfl
      _ = _ := by
        rw [mfderiv_comp q (rotationCLM g).mdifferentiableAt hProj₀,(rotationCLM g).mfderiv_eq]
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : TangentSpace IT q →L[ℝ] Position ↦ L v) hchain
  change q.snd ((mfderiv IB IB (rotationCLM g⁻¹) (rotationCLM g q.proj))
    ((mfderiv IT IB cotProj (F q)) ((mfderiv IT IT F q) v))) =
      q.snd ((mfderiv IT IB cotProj q) v)
  rw [(rotationCLM g⁻¹).mfderiv_eq]
  change (mfderiv IT IB cotProj (F q)) ((mfderiv IT IT F q) v) =
    rotationCLM g ((mfderiv IT IB cotProj q) v) at hv
  exact (congrArg (fun w : Position ↦ q.snd (rotationCLM g⁻¹ w)) hv).trans
    (congrArg (fun w : Position ↦ q.snd w)
      (rotation_inverse_left g ((mfderiv IT IB cotProj q) v)))

theorem nativeCotangentRotation_one (q : NativeCotangent) :
    nativeCotangentRotation 1 q = q := by
  obtain ⟨p,hp⟩ := phaseRieszEquiv.surjective q
  change phaseRieszPack p = q at hp
  rw [← hp,nativeCotangentRotation_Riesz_square,rotation_one,rotation_one]

theorem nativeCotangentRotation_mul (g h : SO3) (q : NativeCotangent) :
    nativeCotangentRotation (g*h) q = nativeCotangentRotation g (nativeCotangentRotation h q) := by
  obtain ⟨p,hp⟩ := phaseRieszEquiv.surjective q
  change phaseRieszPack p = q at hp
  rw [← hp,nativeCotangentRotation_Riesz_square,nativeCotangentRotation_Riesz_square,
    nativeCotangentRotation_Riesz_square,rotation_mul,rotation_mul]

/-- The original group acts by actual fixed native diffeomorphisms:
the inverse is the cotangent lift of the actual inverse matrix. -/
def nativeCotangentRotationDiffeomorph (g : SO3) : NativeCotangent ≃ₘ⟮IT,IT⟯ NativeCotangent where
  toFun := nativeCotangentRotation g
  invFun := nativeCotangentRotation g⁻¹
  left_inv q := by rw [← nativeCotangentRotation_mul,inv_mul_cancel,nativeCotangentRotation_one]
  right_inv q := by rw [← nativeCotangentRotation_mul,mul_inv_cancel,nativeCotangentRotation_one]
  contMDiff_toFun := nativeCotangentRotation_smooth g
  contMDiff_invFun := nativeCotangentRotation_smooth g⁻¹


/-- The native extended cotangent charts are the same actual Euclidean
coordinate map, with the true Hom-fiber coordinate. -/
theorem cotangent_extChart_coordinates (a q : NativeCotangent) :
    extChartAt IT a q = cotCoords q := by
  rw [FiberBundle.extChartAt,PartialEquiv.trans_apply,PartialEquiv.prod_coe]
  change (extChartAt IB a.proj (trivializationAt Cov CotFiber a.proj q).1,
    (trivializationAt Cov CotFiber a.proj q).2) = _
  rw [extChartAt_model_space_eq_id,nativeCotangent_trivialization_coordinates]
  rfl

private theorem cotangent_chart_source (a q : NativeCotangent) :
    q ∈ (chartAt (ModelProd Position Cov) a).source := by
  simp [FiberBundle.chartedSpace_chartAt, mfld_simps, hom_trivializationAt_source,
    TangentBundle.trivializationAt_baseSet,Bundle.Trivial.fiberBundle_trivializationAt']

private theorem cotangent_extChart_inverse (a : NativeCotangent) (x : Position × Cov) :
    (extChartAt IT a).symm x = cotPack x := by
  have hh := (extChartAt IT a).left_inv (x := cotPack x) (by
    rw [extChartAt_source]
    exact cotangent_chart_source a (cotPack x))
  rwa [cotangent_extChart_coordinates,cotCoords_pack] at hh

private theorem cotangentCoords_mfderiv (q : NativeCotangent) :
    mfderiv IT IC cotCoords q = ContinuousLinearMap.id ℝ (Position × Cov) := by
  have h : (extChartAt IT q : NativeCotangent → Position × Cov) = cotCoords :=
    funext (cotangent_extChart_coordinates q)
  rw [← h]
  exact mfderiv_extChartAt_self

theorem cotProj_mfderiv (q : NativeCotangent) :
    mfderiv IT IB cotProj q = ContinuousLinearMap.fst ℝ Position Cov := by
  let proj := ContinuousLinearMap.fst ℝ Position Cov
  have hh : cotProj = proj ∘ cotCoords := rfl
  have hc := (cotCoords_smooth q).mdifferentiableAt (by simp)
  rw [hh,mfderiv_comp q proj.mdifferentiableAt hc,proj.mfderiv_eq,cotangentCoords_mfderiv]
  change proj.comp (ContinuousLinearMap.id ℝ (Position × Cov)) = proj
  exact ContinuousLinearMap.comp_id proj

private theorem cotangent_tangent_transition (a b q : NativeCotangent) :
    tangentCoordChange IT a b q = ContinuousLinearMap.id ℝ (Position × Cov) := by
  have h : (extChartAt IT b : NativeCotangent → Position × Cov) ∘ (extChartAt IT a).symm = id := by
    funext x
    change extChartAt IT b ((extChartAt IT a).symm x) = x
    rw [cotangent_extChart_inverse,cotangent_extChart_coordinates,cotCoords_pack]
  have hr : range IT = (univ : Set (Position × Cov)) := ModelWithCorners.range_eq_univ IT
  rw [tangentCoordChange_def,h,hr,fderivWithin_univ]
  exact (hasFDerivAt_id (𝕜 := ℝ) _).fderiv

abbrev TautologicalFiber (q : NativeCotangent) :=
  TangentSpace IT q →L[ℝ] Bundle.Trivial NativeCotangent ℝ q

def nativeTautologicalSection (q : NativeCotangent) :
    Bundle.TotalSpace ((Position × Cov) →L[ℝ] ℝ) TautologicalFiber :=
  ⟨q,nativeTautological q⟩

/-- The global tautological field is a smooth section of the genuine
native Hom bundle, not merely a family of unglued coordinate covectors. -/
theorem nativeTautological_smooth :
    ContMDiff IT (ModelWithCorners.prod IT 𝓘(ℝ,(Position × Cov) →L[ℝ] ℝ))
      ∞ nativeTautologicalSection := by
  intro q
  refine (contMDiffAt_hom_bundle (F₁ := Position × Cov) (E₁ := TangentSpace IT)
    (F₂ := ℝ) (E₂ := Bundle.Trivial NativeCotangent ℝ) («IB» := IT) (IM := IT) (n := ∞)
    nativeTautologicalSection).2 ⟨contMDiffAt_id,?_⟩
  let coeff : Cov →L[ℝ] ((Position × Cov) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Position × Cov) Position ℝ).flip
      (ContinuousLinearMap.fst ℝ Position Cov)
  have h (z : NativeCotangent) : ContinuousLinearMap.inCoordinates (Position × Cov)
      (TangentSpace IT) ℝ (Bundle.Trivial NativeCotangent ℝ) q z q z (nativeTautological z) =
        coeff (cotCoords z).2 := by
    have hh : (trivializationAt (Position × Cov) (TangentSpace IT) q).symmL ℝ z =
        ContinuousLinearMap.id ℝ (Position × Cov) := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (I := IT) (cotangent_chart_source q z)]
      exact cotangent_tangent_transition q z z
    simp only [ContinuousLinearMap.inCoordinates,Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.continuousLinearMapAt_trivialization,hh,ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id,nativeTautological,cotProj_mfderiv]
    rfl
  change ContMDiffAt IT 𝓘(ℝ,(Position × Cov) →L[ℝ] ℝ) ∞
    (fun z ↦ ContinuousLinearMap.inCoordinates (Position × Cov) (TangentSpace IT) ℝ
      (Bundle.Trivial NativeCotangent ℝ) q z q z (nativeTautological z)) q
  simp only [h]
  have hc : ContMDiff IT ID ∞ (fun z : NativeCotangent ↦ (cotCoords z).2) :=
    contDiff_snd.contMDiff.comp cotCoords_smooth
  have hd : ContMDiff IT 𝓘(ℝ,(Position × Cov) →L[ℝ] Position) ∞
      (fun _ : NativeCotangent ↦ ContinuousLinearMap.fst ℝ Position Cov) := contMDiff_const
  exact (hc.clm_comp hd).contMDiffAt

/-- Literal cross product used by the original equation in PDF 145.
This notation is oriented as in the source, not its negative. -/
def bookCross (x y : Position) : Position := WithLp.toLp 2 ![
  x 1 * y 2 - x 2 * y 1,
  x 2 * y 0 - x 0 * y 2,
  x 0 * y 1 - x 1 * y 0]

/-- The tautological covector evaluated on the book's signed angular
tangent vector equals its printed angular-momentum component. This
does not rebuild the earlier exponential/integral-curve theorem. -/
theorem nativeTautological_angular_component (a x y : Position) :
    nativeTautological (phaseRieszPack (x,y))
      ((bookCross a x,rieszCovector (bookCross a y)) : Position × Cov) =
        rieszCovector (bookCross x y) a := by
  unfold nativeTautological
  rw [cotProj_mfderiv]
  change inner ℝ y (bookCross a x) = inner ℝ (bookCross x y) a
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,Fin.sum_univ_three,
    bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

#print axioms nativeCotangent_trivialization_coordinates
#print axioms rieszCovector_vector
#print axioms nativeCotangentRotation_Riesz_square
#print axioms nativeCotangentRotationDiffeomorph
#print axioms nativeCotangentRotation_preserves_tautological
#print axioms nativeTautological_smooth
#print axioms nativeTautological_angular_component
end CannasHarness.Chapter22ActualSO3CotangentLift
