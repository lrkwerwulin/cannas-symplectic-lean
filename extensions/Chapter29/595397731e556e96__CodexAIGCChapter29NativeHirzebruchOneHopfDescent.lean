import CannasHarness.CodexAIGCChapter29NativeHirzebruchOnePhaseCurvature
import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneEmbedded
import CannasHarness.CodexAIGCChapter25NativeHopfCurvature

/-! A native global Hopf curvature form on the actual projective
carrier, not copied from the H₁ reduction. Local normalized
sections give its values, and the pullback is independent of the
normalized homogeneous lift by the exact circle gauge calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff BigOperators InnerProductSpace
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth

local notation "Iₕ" n => 𝓘(ℝ,HopfAffine n)
local notation "I𝒞" n => 𝓘(ℝ,HopfCoords n)

def hirzHopfRawAffineSection (n : ℕ) (i : Fin (n+1)) (z : HopfAffine n) : HopfCoords n :=
  complexCoordinates n (hopfAffineSection n i z).val

theorem hirzHopfRawAffineSection_contDiff (n : ℕ) (i : Fin (n+1)) :
    ContDiff ℝ ∞ (hirzHopfRawAffineSection n i) := by
  let a (z : HopfAffine n) := hopfAffineHom n i z
  let f (z : HopfAffine n) := realifyHopfCoords n (a z)
  have hf : ContDiff ℝ ∞ f :=
    (realifyHopfCoordsCLM n).contDiff.comp (hopfAffineHom_contDiff n i)
  have hn (z : HopfAffine n) : f z ≠ 0 := realifyHopfCoords_ne_zero n (hopfAffineRaw n i z)
  have hr : ContDiff ℝ ∞ (fun z : HopfAffine n ↦ ‖f z‖⁻¹) := by
    apply contDiff_iff_contDiffAt.2
    intro z
    exact ((contDiffAt_norm ℝ (hn z)).comp z hf.contDiffAt).inv (norm_ne_zero_iff.mpr (hn z))
  have hc : ContDiff ℝ ∞ (fun z : HopfAffine n ↦ (↑(‖f z‖⁻¹) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hr
  have he : hirzHopfRawAffineSection n i = fun z ↦ (↑(‖f z‖⁻¹) : ℂ) • a z :=
    funext fun z ↦ normalizeHopfRaw_complexCoords n (hopfAffineRaw n i z)
  rw [he]
  apply contDiff_pi.2
  intro k
  exact hc.mul (contDiff_pi.mp (hopfAffineHom_contDiff n i) k)

private theorem hirzHopfComplexEnergy (n : ℕ) (z : ReebSphereAmbient n) :
    (∑ i, Complex.normSq (complexCoordinates n z i)) = ‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_coords]
  simp only [Complex.normSq_apply,complexCoordinates]

theorem hirzHopfSphereComplex_unit (n : ℕ) (s : ReebUnitSphere n) :
    (∑ i, Complex.normSq (complexCoordinates n s.val i)) = 1 := by
  let z : ReebSphereAmbient n := s.val
  have hz : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
  calc
    _ = ‖z‖^2 := hirzHopfComplexEnergy n z
    _ = 1 := by rw [hz,one_pow]

def hirzHopfCanonicalSection (n : ℕ) (i : Fin (n+1)) (p : HopfProjective n) : HopfCoords n :=
  hirzHopfRawAffineSection n i (hopfAffineCoordinates n i p)

theorem hirzHopfCanonicalSection_unit (n : ℕ) (i : Fin (n+1)) (p : HopfProjective n) :
    (∑ j, Complex.normSq (hirzHopfCanonicalSection n i p j)) = 1 :=
  hirzHopfSphereComplex_unit n (hopfAffineSection n i (hopfAffineCoordinates n i p))

theorem hirzHopfCanonicalSection_pivot_ne_zero (n : ℕ) (i : Fin (n+1)) (p : HopfProjective n) :
    hirzHopfCanonicalSection n i p i ≠ 0 := by
  obtain ⟨a,ha,he⟩ := hopfAffineSection_pivot n i (hopfAffineCoordinates n i p)
  change complexCoordinates n (hopfAffineSection n i (hopfAffineCoordinates n i p)).val i ≠ 0
  rw [he]
  exact Complex.ofReal_ne_zero.mpr ha.ne'

theorem hirzHopfCanonicalSection_ne_zero (n : ℕ) (i : Fin (n+1)) (p : HopfProjective n) :
    hirzHopfCanonicalSection n i p ≠ 0 :=
  fun h ↦ hirzHopfCanonicalSection_pivot_ne_zero n i p (congrFun h i)

theorem hirzHopfCanonicalSection_projects (n : ℕ) (i : Fin (n+1)) (p : HopfProjective n)
    (hp : p ∈ hopfAffineDomain n i) :
    Projectivization.mk ℂ (hirzHopfCanonicalSection n i p) (hirzHopfCanonicalSection_ne_zero n i p) = p := by
  change hopfProjectivization n (hopfAffineSection n i (hopfAffineCoordinates n i p)) = _
  rw [hopfAffineSection_projects,hopfFromAffine_affineCoordinates n i p hp]

theorem hirzHopfCanonicalSection_contMDiffOn (n : ℕ) (i : Fin (n+1)) :
    ContMDiffOn (Iₕ n) (I𝒞 n) ∞ (hirzHopfCanonicalSection n i) (hopfAffineDomain n i) := by
  have hm : hopfProjectivePartialChart n i ∈ atlas (HopfAffine n) (HopfProjective n) := ⟨i,rfl⟩
  have hh : ContMDiffOn (Iₕ n) (Iₕ n) ∞ (hopfAffineCoordinates n i) (hopfAffineDomain n i) :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hm)
  exact (hirzHopfRawAffineSection_contDiff n i).contMDiff.comp_contMDiffOn hh

/-- Independent global projective form: the normalized Hopf
curvature in the local projective sections. The selection of a
pivot is immaterial by the arbitrary-lift pullback theorem. -/
def hirzHopfProjectiveCurvature (n : ℕ) : Form (HopfAffine n) (HopfProjective n) 2 :=
  fun p ↦ Form.pullback (E := HopfAffine n)
    (hirzHopfCanonicalSection n (Classical.choose (hopfAffineDomains_cover n p)))
    (hirzComplexCurvature n) p

private theorem hirzSameProjective_unit_phase (n : ℕ) (q r : HopfCoords n)
    (hq : q ≠ 0) (hr : r ≠ 0)
    (huQ : (∑ j, Complex.normSq (q j)) = 1) (huR : (∑ j, Complex.normSq (r j)) = 1)
    (i : Fin (n+1)) (hi : r i ≠ 0)
    (he : Projectivization.mk ℂ q hq = Projectivization.mk ℂ r hr) :
    q = (q i / r i) • r ∧ Complex.normSq (q i / r i) = 1 := by
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 he
  have hci : c*r i = q i := congrFun hc i
  have hq' : q i / r i = c := (div_eq_iff hi).2 hci.symm
  rw [hq']
  refine ⟨hc.symm,?_⟩
  rw [← hc] at huQ
  have H (j : Fin (n+1)) :
      Complex.normSq ((c • r : HopfCoords n) j) = Complex.normSq c*Complex.normSq (r j) :=
    Complex.normSq_mul _ _
  simp only [H,← Finset.mul_sum,huR,mul_one] at huQ
  exact huQ

/-- Exact pullback along an arbitrary smooth-in-the-germ normalized
homogeneous lift of the genuine projective map. This proves descent
and checks the independence of every chosen local section. -/
theorem hirzHopfProjectiveCurvature_pullback_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (P : E → HopfProjective n) (q : E → HopfCoords n) (x : E)
    (hP : ContMDiffAt 𝓘(ℝ,E) (Iₕ n) ∞ P x)
    (hq : DifferentiableAt ℝ q x) (hne : ∀ t, q t ≠ 0)
    (hu : ∀ t, (∑ j, Complex.normSq (q t j)) = 1)
    (hπ : ∀ t, Projectivization.mk ℂ (q t) (hne t) = P t) :
    Form.pullback (E := E) P (hirzHopfProjectiveCurvature n) x =
      Form.pullback (E := E) q (hirzComplexCurvature n) x := by
  let i := Classical.choose (hopfAffineDomains_cover n (P x))
  have hi : P x ∈ hopfAffineDomain n i := Classical.choose_spec (hopfAffineDomains_cover n (P x))
  let g := hirzHopfCanonicalSection n i
  let r := g ∘ P
  have hg : ContMDiffAt (Iₕ n) (I𝒞 n) ∞ g (P x) :=
    ((hirzHopfCanonicalSection_contMDiffOn n i) _ hi).contMDiffAt
      ((hopfAffineDomain_open n i).mem_nhds hi)
  have hr : DifferentiableAt ℝ r x := (hg.comp x hP).contDiffAt.differentiableAt (by simp)
  let c : E → ℂ := fun t ↦ q t i / r t i
  have hc : DifferentiableAt ℝ c x := by
    let L : HopfCoords n →L[ℝ] ℂ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℂ) i
    have hqi : DifferentiableAt ℝ (fun t ↦ q t i) x := L.differentiableAt.comp x hq
    have hri : DifferentiableAt ℝ (fun t ↦ r t i) x := L.differentiableAt.comp x hr
    have hrI : r x i ≠ 0 := hirzHopfCanonicalSection_pivot_ne_zero n i (P x)
    have heq : c = (fun t : E ↦ q t i) * (fun t : E ↦ r t i)⁻¹ :=
      funext fun t ↦ div_eq_mul_inv _ _
    rw [heq]
    exact hqi.mul (hri.inv hrI)
  have hpOpen : ∀ᶠ t in 𝓝 x, P t ∈ hopfAffineDomain n i :=
    hP.continuousAt.eventually_mem ((hopfAffineDomain_open n i).mem_nhds hi)
  have he : ∀ᶠ t in 𝓝 x, q t = c t • r t ∧ Complex.normSq (c t) = 1 := by
    filter_upwards [hpOpen] with t ht
    exact hirzSameProjective_unit_phase n (q t) (r t) (hne t)
      (hirzHopfCanonicalSection_ne_zero n i (P t)) (hu t)
      (hirzHopfCanonicalSection_unit n i (P t)) i
      (hirzHopfCanonicalSection_pivot_ne_zero n i (P t))
      ((hπ t).trans (hirzHopfCanonicalSection_projects n i (P t) ht).symm)
  have hQ : q =ᶠ[𝓝 x] fun t ↦ c t • r t := he.mono (fun _ ht ↦ ht.1)
  have hC : (fun t ↦ Complex.normSq (c t)) =ᶠ[𝓝 x] fun _ ↦ 1 := he.mono (fun _ ht ↦ ht.2)
  have hR : (fun t ↦ ∑ j, Complex.normSq (r t j)) =ᶠ[𝓝 x] fun _ ↦ 1 :=
    Filter.Eventually.of_forall (fun t ↦ hirzHopfCanonicalSection_unit n i (P t))
  have hGauge := hirzComplexCurvature_phase_germ n r c x hr hc hR hC
  have hEq : Form.pullback (E := E) q (hirzComplexCurvature n) x =
      Form.pullback (E := E) (fun t ↦ c t • r t) (hirzComplexCurvature n) x := by
    change hirzFlatCoeff (Form.pullback (E := E) q (hirzComplexCurvature n)) x =
      hirzFlatCoeff (Form.pullback (E := E) (fun t ↦ c t • r t) (hirzComplexCurvature n)) x
    rw [hirzFlat_pullbackValue,hirzFlat_pullbackValue,hQ.eq_of_nhds,hQ.fderiv_eq]
  have hComp : Form.pullback (E := E) r (hirzComplexCurvature n) x =
      Form.pullback (E := E) P (hirzHopfProjectiveCurvature n) x := by
    let A : E →L[ℝ] HopfAffine n := mfderiv 𝓘(ℝ,E) (Iₕ n) P x
    let B : HopfAffine n →L[ℝ] HopfCoords n := mfderiv (Iₕ n) (I𝒞 n) g (P x)
    let D : E →L[ℝ] HopfCoords n := mfderiv 𝓘(ℝ,E) (I𝒞 n) r x
    let w : HopfCoords n [⋀^Fin 2]→L[ℝ] ℝ :=
      hirzFlatCoeff (hirzComplexCurvature n) (r x)
    have hpp : MDifferentiableAt 𝓘(ℝ,E) (Iₕ n) P x := hP.mdifferentiableAt (by simp)
    have hgg : MDifferentiableAt (Iₕ n) (I𝒞 n) g (P x) := hg.mdifferentiableAt (by simp)
    have hd : D = B.comp A := mfderiv_comp x hgg hpp
    change w.compContinuousLinearMap D =
      (w.compContinuousLinearMap B).compContinuousLinearMap A
    refine (congrArg (fun L : E →L[ℝ] HopfCoords n ↦ w.compContinuousLinearMap L) hd).trans ?_
    apply ContinuousAlternatingMap.ext
    intro u
    rfl
  calc
    _ = Form.pullback (E := E) r (hirzComplexCurvature n) x := hComp.symm
    _ = Form.pullback (E := E) (fun t ↦ c t • r t) (hirzComplexCurvature n) x := hGauge.symm
    _ = _ := hEq.symm

end CannasHarness.Delzant.Ch29Hirzebruch
