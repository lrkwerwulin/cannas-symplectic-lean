import CannasHarness.Chapter28NativeComplexModuleFromJ
import CannasHarness.Chapter28ActualCommonRealSelfAdjoint

/-! Spectral subspaces of an actual real symmetric operator with a
commuting genuine complex structure. The signed subspaces are the spans
of the actual real-eigenvalue eigenspaces; no weights or parity supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2200000
noncomputable section
open Set
open LinearMap
namespace CannasHarness.Smooth.Ch27HW21HessianEven
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28ActualCommonRealSelfAdjoint
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The span of the literal eigenspaces in a specified spectral band. -/
def hw21HessianSpectralBand (S : E →ₗ[ℝ] E) (I : Set ℝ) : Submodule ℝ E :=
  Submodule.span ℝ {u : E | ∃ a : ℝ, a ∈ I ∧ S u = a • u}

def hw21HessianPositive (S : E →ₗ[ℝ] E) : Submodule ℝ E := hw21HessianSpectralBand S (Ioi 0)
def hw21HessianNegative (S : E →ₗ[ℝ] E) : Submodule ℝ E := hw21HessianSpectralBand S (Iio 0)

theorem hw21Hessian_singletonBand (S : E →ₗ[ℝ] E) (a : ℝ) :
    hw21HessianSpectralBand S {a} = (S - a • LinearMap.id).ker := by
  have h : {u : E | ∃ b : ℝ, b ∈ ({a} : Set ℝ) ∧ S u = b • u} =
      ((S - a • LinearMap.id).ker : Set E) := by
    ext u
    change (∃ b : ℝ, b = a ∧ S u = b • u) ↔ S u - a • u = 0
    simp [sub_eq_zero]
  rw [hw21HessianSpectralBand,h,Submodule.span_eq]

theorem hw21HessianSpectralBand_invariant (S J : E →ₗ[ℝ] E)
    (hComm : ∀ u : E, S (J u) = J (S u)) (I : Set ℝ) :
    ∀ u ∈ hw21HessianSpectralBand S I, J u ∈ hw21HessianSpectralBand S I := by
  let W := hw21HessianSpectralBand S I
  have h : W ≤ W.comap J := by
    apply Submodule.span_le.mpr
    intro u hu
    obtain ⟨a,ha,he⟩ := hu
    apply (show J u ∈ W → u ∈ W.comap J from fun hh => hh)
    apply Submodule.subset_span
    exact ⟨a,ha,by rw [hComm,he,map_smul]⟩
  exact fun _ hu => h hu

variable [FiniteDimensional ℝ E]

theorem hw21JStableSubmodule_even (J : E →ₗ[ℝ] E) (hJ : ∀ u : E, J (J u) = -u)
    (V : Submodule ℝ E) (hV : ∀ u ∈ V, J u ∈ V) : Even (Module.finrank ℝ V) := by
  let J' : V →ₗ[ℝ] V := LinearMap.codRestrict V (J.comp V.subtype) (fun u => hV u.val u.property)
  have hJ' (u : V) : J' (J' u) = -u := Subtype.ext (hJ u.val)
  letI : Module ℂ V := nativeJComplexModule J' hJ'
  refine ⟨Module.finrank ℂ V,?_⟩
  simpa only [two_mul] using nativeJComplex_finrank J' hJ'

theorem hw21HessianSpectralBand_even (S J : E →ₗ[ℝ] E)
    (hJ : ∀ u : E, J (J u) = -u) (hComm : ∀ u : E, S (J u) = J (S u)) (I : Set ℝ) :
    Even (Module.finrank ℝ (hw21HessianSpectralBand S I)) :=
  hw21JStableSubmodule_even J hJ _ (hw21HessianSpectralBand_invariant S J hComm I)

omit [FiniteDimensional ℝ E] in
/-- Disjoint real spectral bands are orthogonal for the actual metric. -/
theorem hw21HessianSpectralBand_orthogonal (g : LinearMap.BilinForm ℝ E)
    (S : E →ₗ[ℝ] E) (hSelf : ∀ u v : E, g (S u) v = g u (S v))
    (I H : Set ℝ) (hd : Disjoint I H) :
    ∀ u ∈ hw21HessianSpectralBand S I, ∀ v ∈ hw21HessianSpectralBand S H, g u v = 0 := by
  intro u hu v hv
  have hv' (a : E) (ha : ∃ r : ℝ, r ∈ I ∧ S a = r • a) : g a v = 0 := by
    have h : hw21HessianSpectralBand S H ≤ (g a).ker := by
      apply Submodule.span_le.mpr
      intro b hb
      obtain ⟨r,hr,hRa⟩ := ha
      obtain ⟨s,hs,hSb⟩ := hb
      have de : r ≠ s := fun he => Set.disjoint_left.mp hd hr (he.symm ▸ hs)
      have he := hSelf a b
      rw [hRa,hSb,map_smul,map_smul,LinearMap.smul_apply] at he
      change r * g a b = s * g a b at he
      change g a b = 0
      exact (mul_eq_zero.mp (show (r-s) * g a b = 0 by rw [sub_mul,he,sub_self])).resolve_left
        (sub_ne_zero.mpr de)
    exact h hv
  have h : hw21HessianSpectralBand S I ≤ (g.flip v).ker := Submodule.span_le.mpr hv'
  exact h hu

/-- The actual self-adjoint operator has no missing real spectral
directions. Zero, positive and negative bands span the original space. -/
theorem hw21Hessian_spectralSplit (g : LinearMap.BilinForm ℝ E)
    (S : E →ₗ[ℝ] E) (hSym : ∀ u v : E, g u v = g v u)
    (hPos : ∀ u : E,u ≠ 0 → 0 < g u u) (hSelf : ∀ u v : E,g (S u) v = g u (S v)) :
    (S.ker ⊔ hw21HessianPositive S) ⊔ hw21HessianNegative S = ⊤ := by
  let F : Unit → E →ₗ[ℝ] E := fun _ => S
  have hFS (i : Unit) (u v : E) : g (F i u) v = g u (F i v) := hSelf u v
  have hFC (i j : Unit) (u : E) : F i (F j u) = F j (F i u) := rfl
  have h := actualCommonRealEigenvectors_span g F hSym hPos hFS hFC
  apply top_le_iff.mp
  rw [←h]
  apply Submodule.span_le.mpr
  intro u hu
  obtain ⟨a,ha⟩ := hu ()
  change S u = a • u at ha
  let W := (S.ker ⊔ hw21HessianPositive S) ⊔ hw21HessianNegative S
  have hN : hw21HessianNegative S ≤ W := le_sup_right
  have hP : hw21HessianPositive S ≤ W := le_trans le_sup_right le_sup_left
  have hK : S.ker ≤ W := le_trans le_sup_left le_sup_left
  rcases lt_trichotomy a 0 with ha' | rfl | ha'
  · have he : u ∈ hw21HessianNegative S := Submodule.subset_span ⟨a,ha',ha⟩
    exact hN he
  · have he : u ∈ S.ker := by
      change S u = 0
      simpa only [zero_smul] using ha
    exact hK he
  · have he : u ∈ hw21HessianPositive S := Submodule.subset_span ⟨a,ha',ha⟩
    exact hP he

#print axioms hw21Hessian_singletonBand
#print axioms hw21HessianSpectralBand_even
#print axioms hw21HessianSpectralBand_orthogonal
#print axioms hw21Hessian_spectralSplit
end CannasHarness.Smooth.Ch27HW21HessianEven
