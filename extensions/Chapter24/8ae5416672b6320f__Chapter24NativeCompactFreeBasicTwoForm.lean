import CannasHarness.Chapter24NativeCompactFreeOrbitProjection
import CannasHarness.Chapter24ActualBasicTwoTensorLinear

/-! Pointwise descent of an invariant two-form that annihilates the
actual vertical tangent of the native compact free orbit projection.
Smoothness and closedness are separate conclusions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24NativeCompactFreeBasicTwoForm
open Ch24NativeCompactFreeOrbit Ch24NativeCompactFreeOrbitProjection
open Ch24ActualOrbitPatchProjection Ch24ActualOrbitCommonModel Ch24ActualBasicTwoTensorLinear

variable {C K H X : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group H] [TopologicalSpace H] [CompactSpace H] [ChartedSpace C H] [LieGroup 𝓘(ℝ,C) ∞ H]
  [TopologicalSpace X] [T2Space X] [ChartedSpace K X] [IsManifold 𝓘(ℝ,K) ∞ X]
  (a : SmoothAction C H K X)
  (hf : ∀ (g : H) (x : X), a.action g x = x → g = 1)

local notation "Q" => NativeActionOrbitQuotient a
local notation "q" => nativeActionOrbitProjection a
local notation "F" => NativeOrbitCommonCoordinates C K
local notation "IK" => 𝓘(ℝ,K)
local notation "IF" => 𝓘(ℝ,F)
local notation "AQ" => nativeCompactFreeOrbitChartedSpace a hf

/-- The actual differential of the literal orbit projection. -/
def nativeCompactFreeOrbitDifferential (p : X) : K →L[ℝ] F :=
  letI := AQ
  mfderiv IK IF q p

local notation "D" => nativeCompactFreeOrbitDifferential a hf

theorem native_compactFreeOrbit_fixedAction_tangent (g : H) (p : X) :
    (D (a.action g p)).comp (mfderiv IK IK (a.action g) p) = D p := by
  letI := AQ
  have hg : ContMDiff IK IK ∞ (a.action g) := a.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hq := native_compactFreeOrbitProjection_smooth a hf
  have hd := mfderiv_comp (I := IK) (I' := IK) (I'' := IF) p
    (hq.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have he : q ∘ a.action g = q := funext fun x ↦
    (nativeActionOrbitProjection_eq_iff a (a.action g x) x).mpr ⟨g,rfl⟩
  rw [he] at hd
  exact hd.symm

variable (Ω : Form K X 2)

/-- The horizontally invariant data are measured using the true
quotient differential, not any auxiliary distribution. -/
def NativeCompactFreeTwoFormBasic : Prop :=
  (∀ g : H, Form.pullback (E := K) («F» := K) (a.action g) Ω = Ω) ∧
    ∀ (p : X) (u : K), D p u = 0 → ∀ v : K, Ω p ![u,v] = 0

/-- No smooth selection of orbit transporters or of tangent lifts
is required for independence of the real two-tensor value. -/
theorem native_compactFreeOrbit_twoForm_lifts_eq (hBasic : NativeCompactFreeTwoFormBasic a hf Ω)
    (p r : X) (he : q p = q r) (u v u' v' : K)
    (hu : D p u = D r u') (hv : D p v = D r v') :
    Ω p ![u,v] = Ω r ![u',v'] := by
  obtain ⟨g,hg⟩ := (nativeActionOrbitProjection_eq_iff a r p).mp he.symm
  let dg : K →L[ℝ] K := mfderiv IK IK (a.action g) p
  have hD : (D (a.action g p)).comp dg = D p :=
    native_compactFreeOrbit_fixedAction_tangent a hf g p
  rw [hg] at hD
  have hDiff (x y : K) (hxy : D r x = D r y) : ∀ t : K, Ω r ![x-y,t] = 0 := by
    apply hBasic.2 r
    rw [map_sub,hxy,sub_self]
  have heval := congrArg (fun η : Form K X 2 ↦ η p ![u,v]) (hBasic.1 g)
  change Ω (a.action g p) (fun i ↦ dg (![u,v] i)) = Ω p ![u,v] at heval
  have hvec : (fun i ↦ dg (![u,v] i)) = ![dg u,dg v] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec,hg] at heval
  let B : K [⋀^Fin 2]→L[ℝ] ℝ := Ω r
  have hu' : D r (dg u) = D r u' := (DFunLike.congr_fun hD u).trans hu
  have hv' : D r (dg v) = D r v' := (DFunLike.congr_fun hD v).trans hv
  exact heval.symm.trans (native_twoTensor_eq_of_radicalDifferences (K := K) B
    (dg u) u' (dg v) v' (hDiff (dg u) u' hu') (hDiff (dg v) v' hv'))

omit [FiniteDimensional ℝ C] [FiniteDimensional ℝ K] [CompactSpace H] [LieGroup 𝓘(ℝ,C) ∞ H]
  [T2Space X] [IsManifold IK ∞ X] in
theorem native_compactFreeOrbit_representative_exists (y : Q) : ∃ x : X, q x = y :=
  (nativeActionOrbitProjection_openQuotient a).surjective y

def nativeCompactFreeOrbitRepresentative (y : Q) : X :=
  Classical.choose (native_compactFreeOrbit_representative_exists a y)

local notation "rep" => nativeCompactFreeOrbitRepresentative a

omit [FiniteDimensional ℝ C] [FiniteDimensional ℝ K] [CompactSpace H] [LieGroup 𝓘(ℝ,C) ∞ H]
  [T2Space X] [IsManifold IK ∞ X] in
theorem native_compactFreeOrbitRepresentative_spec (y : Q) : q (rep y) = y :=
  Classical.choose_spec (native_compactFreeOrbit_representative_exists a y)

theorem native_compactFreeOrbitDifferential_rightInverse_exists (p : X) :
    ∃ T : F →L[ℝ] K, (D p).comp T = ContinuousLinearMap.id ℝ F :=
  (D p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (native_compactFreeOrbitProjection_mfderiv_surjective a hf p))

def nativeCompactFreeOrbitTangentLift (p : X) : F →L[ℝ] K :=
  Classical.choose (native_compactFreeOrbitDifferential_rightInverse_exists a hf p)

local notation "T" => nativeCompactFreeOrbitTangentLift a hf

theorem native_compactFreeOrbitTangentLift_spec (p : X) (v : F) : D p (T p v) = v :=
  DFunLike.congr_fun (Classical.choose_spec (native_compactFreeOrbitDifferential_rightInverse_exists a hf p)) v

/-- The actual continuous alternating tensor at each class, defined
before any assumption of regularity or even of descent existence. -/
def nativeCompactFreeReducedTwoForm :
    letI := AQ
    Form F Q 2 :=
  fun y ↦ (Ω (rep y)).compContinuousLinearMap (T (rep y))

local notation "eta" => nativeCompactFreeReducedTwoForm a hf Ω

theorem native_compactFreeReducedTwoForm_on_tangent_lifts (hBasic : NativeCompactFreeTwoFormBasic a hf Ω)
    (p : X) (y : Q) (hy : q p = y) (U V : F) (u v : K)
    (hu : D p u = U) (hv : D p v = V) :
    letI := AQ
    eta y ![U,V] = Ω p ![u,v] := by
  letI := AQ
  let x := rep y
  have hxy : q x = q p := (native_compactFreeOrbitRepresentative_spec a y).trans hy.symm
  have hU : D x (T x U) = D p u := (native_compactFreeOrbitTangentLift_spec a hf x U).trans hu.symm
  have hV : D x (T x V) = D p v := (native_compactFreeOrbitTangentLift_spec a hf x V).trans hv.symm
  change Ω x (fun i ↦ T x (![U,V] i)) = Ω p ![u,v]
  have hvec : (fun i ↦ T x (![U,V] i)) = ![T x U,T x V] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
  exact native_compactFreeOrbit_twoForm_lifts_eq a hf Ω hBasic x p hxy
    (T x U) (T x V) u v hU hV

theorem native_compactFreeReducedTwoForm_pullback (hBasic : NativeCompactFreeTwoFormBasic a hf Ω) :
    letI := AQ
    Form.pullback q eta = Ω := by
  letI := AQ
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have h := native_compactFreeReducedTwoForm_on_tangent_lifts a hf Ω hBasic
    p (q p) rfl (D p (v 0)) (D p (v 1)) (v 0) (v 1) rfl rfl
  change eta (q p) (fun i ↦ D p (v i)) = Ω p v
  have hvec : (fun i ↦ D p (v i)) = ![D p (v 0),D p (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec,h]
  exact congrArg (Ω p) (native_twoVector_pair_eta v)

/-- Actual surjectivity at the point and tangent level makes this
pullback injective, without requiring smoothness of either tensor. -/
theorem native_compactFreeOrbit_pullback_twoForms_injective :
    letI := AQ
    Injective (Form.pullback q : Form F Q 2 → Form K X 2) := by
  letI := AQ
  intro ξ ζ h
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  let p := rep y
  have hp : q p = y := native_compactFreeOrbitRepresentative_spec a y
  have h' := congrArg (fun A : Form K X 2 ↦ A p (fun i ↦ T p (v i))) h
  change ξ (q p) (fun i ↦ D p (T p (v i))) = ζ (q p) (fun i ↦ D p (T p (v i))) at h'
  have hv : (fun i ↦ D p (T p (v i))) = v :=
    funext (fun i ↦ native_compactFreeOrbitTangentLift_spec a hf p (v i))
  rwa [hv,hp] at h'

theorem native_compactFreeReducedTwoForm_existsUnique (hBasic : NativeCompactFreeTwoFormBasic a hf Ω) :
    letI := AQ
    ∃! A : Form F Q 2, Form.pullback q A = Ω := by
  letI := AQ
  have h := native_compactFreeReducedTwoForm_pullback a hf Ω hBasic
  exact ⟨eta,h,fun A hA ↦ (native_compactFreeOrbit_pullback_twoForms_injective a hf) (hA.trans h.symm)⟩

#print axioms native_compactFreeOrbit_twoForm_lifts_eq
#print axioms nativeCompactFreeReducedTwoForm
#print axioms native_compactFreeReducedTwoForm_on_tangent_lifts
#print axioms native_compactFreeReducedTwoForm_pullback
#print axioms native_compactFreeOrbit_pullback_twoForms_injective
#print axioms native_compactFreeReducedTwoForm_existsUnique
end CannasHarness.Smooth.Ch24NativeCompactFreeBasicTwoForm

