import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The independent smooth incidence structure agrees locally with
the actual ambient projective coordinates: the inclusion is
smooth, and every incidence chart read extends smoothly to the
corresponding ambient open product. Its tangent map is injective. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Topology
open CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "P₁" => HopfProjective 1
local notation "P₂" => HopfProjective 2
local notation "Iₕ" n => 𝓘(ℝ,HopfAffine n)
local notation "Iₐ" => ModelWithCorners.prod (Iₕ 2) (Iₕ 1)
local notation "I꜀" => 𝓘(ℝ,ℂ)

private theorem hirzBlowupAffine_projective_contMDiff (n : ℕ) (i : Fin (n+1)) :
    ContMDiff (Iₕ n) (Iₕ n) ∞ (hopfFromAffine n i) := by
  have hm : hopfProjectivePartialChart n i ∈ atlas (HopfAffine n) (HopfProjective n) := ⟨i,rfl⟩
  have h := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := Iₕ n) (n := ∞) hm)
  change ContMDiffOn (Iₕ n) (Iₕ n) ∞ (hopfFromAffine n i) univ at h
  exact contMDiffOn_univ.mp h

private theorem hirzBlowupFamily_projective_contMDiff (n : ℕ)
    (v : HirzPivotParams → HopfCoords n) (hv : ContDiff ℝ ∞ v) (hne : ∀ u, v u ≠ 0) :
    ContMDiff Iₚ (Iₕ n) ∞ (fun u ↦ Projectivization.mk ℂ (v u) (hne u)) := by
  intro u
  let x (w : HirzPivotParams) := Projectivization.mk ℂ (v w) (hne w)
  obtain ⟨i,hi⟩ := hopfAffineDomains_cover n (x u)
  have hu : v u i ≠ 0 := (hopfAffineDomain_mk n i ⟨v u,hne u⟩).1 hi
  have h (k : Fin (n+1)) : ContDiff ℝ ∞ (fun w ↦ v w k) := contDiff_pi.mp hv k
  let r (w : HirzPivotParams) := hopfAffineRatios n i (v w)
  have hr : ContDiffAt ℝ ∞ r u := by
    apply contDiffAt_pi.2
    intro k
    change ContDiffAt ℝ ∞ (fun w ↦ v w (i.succAbove k) / v w i) u
    simpa only [div_eq_mul_inv] using
      (h (i.succAbove k)).contDiffAt.mul ((h i).contDiffAt.inv hu)
  apply ((hirzBlowupAffine_projective_contMDiff n i).contMDiffAt.comp u hr.contMDiffAt).congr_of_eventuallyEq
  have ne : ∀ᶠ w in 𝓝 u, v w i ≠ 0 :=
    (h i).continuous.continuousAt.eventually_mem (isOpen_compl_singleton.mem_nhds hu)
  filter_upwards [ne] with w hw
  change x w = hopfFromAffine n i (r w)
  have hW : x w ∈ hopfAffineDomain n i := (hopfAffineDomain_mk n i ⟨v w,hne w⟩).2 hw
  exact (hopfFromAffine_affineCoordinates n i (x w) hW).symm

theorem hirzBlowupInclusion_contMDiff :
    ContMDiff Iₚ Iₐ ∞ (Subtype.val : HirzOneIncidence → P₂ × P₁) := by
  intro p
  obtain ⟨⟨i,j⟩,hp⟩ := hirzBlowupDomains_cover p
  let f : HirzPivotParams → P₂ × P₁ := fun u ↦ (hirzBlowupParam i j u).val
  have hf₁ : ContMDiff Iₚ (Iₕ 2) ∞ (fun u ↦ (f u).1) :=
    hirzBlowupFamily_projective_contMDiff 2 _ (hirzBlowupTriple_contDiff i j)
      (fun u ↦ hirzBlowupTriple_ne_zero _ _ (hopfAffineHom_ne_zero 1 i u.1)
        (hopfAffineHom_ne_zero 1 j u.2))
  have hf₂ : ContMDiff Iₚ (Iₕ 1) ∞ (fun u ↦ (f u).2) :=
    (hirzBlowupAffine_projective_contMDiff 1 i).comp contDiff_fst.contMDiff
  have hread : ContMDiffAt Iₚ Iₚ ∞ (hirzBlowupRead i j) p :=
    (hirzBlowupRead_contMDiffOn i j _ hp).contMDiffAt ((hirzBlowupDomain_isOpen i j).mem_nhds hp)
  apply (((hf₁.prodMk hf₂).contMDiffAt).comp p hread).congr_of_eventuallyEq
  filter_upwards [(hirzBlowupDomain_isOpen i j).mem_nhds hp] with q hq
  exact congrArg Subtype.val (hirzBlowupParam_read q i j hq).symm

def hirzBlowupAmbientDomain (i j : Fin 2) : Set (P₂ × P₁) :=
  {p | p.2 ∈ hopfAffineDomain 1 i ∧ p.1 ∈ hopfAffineDomain 2 (hirzBlowupAmbientPivot i j)}

theorem hirzBlowupAmbientDomain_isOpen (i j : Fin 2) : IsOpen (hirzBlowupAmbientDomain i j) :=
  ((hopfAffineDomain_open 1 i).preimage continuous_snd).inter
    ((hopfAffineDomain_open 2 _).preimage continuous_fst)

def hirzBlowupAmbientRead (i j : Fin 2) (p : P₂ × P₁) : HirzPivotParams :=
  (hopfAffineCoordinates 1 i p.2,
    fun _ ↦ hirzBlowupRatio (hirzBlowupAmbientNumerator i j) (hirzBlowupAmbientPivot i j) p.1)

private theorem hirzBlowupAmbientRatio_contMDiffOn (k l : Fin 3) :
    ContMDiffOn (Iₕ 2) I꜀ ∞ (hirzBlowupRatio k l) (hopfAffineDomain 2 l) := by
  have hm : hopfProjectivePartialChart 2 l ∈ atlas (HopfAffine 2) P₂ := ⟨l,rfl⟩
  have h : ContMDiffOn (Iₕ 2) (Iₕ 2) ∞ (hopfAffineCoordinates 2 l) (hopfAffineDomain 2 l) :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hm)
  have hf : ContMDiff (Iₕ 2) I꜀ ∞ (fun u ↦ hopfAffineHom 2 l u k) :=
    ((contDiff_pi.mp (hopfAffineHom_contDiff 2 l) k)).contMDiff
  apply (hf.comp_contMDiffOn h).congr
  intro q hq
  have hq' : hopfFromAffine 2 l (hopfAffineCoordinates 2 l q) = q :=
    hopfFromAffine_affineCoordinates 2 l q hq
  conv_lhs => rw [← hq']
  change hopfAffineHom 2 l (hopfAffineCoordinates 2 l q) k /
    hopfAffineHom 2 l (hopfAffineCoordinates 2 l q) l = _
  rw [hopfAffineHom_pivot,div_one]
  rfl

theorem hirzBlowupAmbientRead_contMDiffOn (i j : Fin 2) :
    ContMDiffOn Iₐ Iₚ ∞ (hirzBlowupAmbientRead i j) (hirzBlowupAmbientDomain i j) := by
  let k := hirzBlowupAmbientNumerator i j
  let l := hirzBlowupAmbientPivot i j
  have hFst : ContMDiff Iₐ (Iₕ 2) ∞ (Prod.fst : P₂ × P₁ → P₂) := contMDiff_fst
  have hSnd : ContMDiff Iₐ (Iₕ 1) ∞ (Prod.snd : P₂ × P₁ → P₁) := contMDiff_snd
  have h₁ := (hirzHopfAffineCoords_contMDiffOn i).comp hSnd.contMDiffOn
    (show MapsTo (Prod.snd : P₂ × P₁ → P₁) (hirzBlowupAmbientDomain i j) _ from fun _ hx ↦ hx.1)
  have h₂ := (hirzBlowupAmbientRatio_contMDiffOn k l).comp hFst.contMDiffOn
    (show MapsTo (Prod.fst : P₂ × P₁ → P₂) (hirzBlowupAmbientDomain i j) _ from fun _ hx ↦ hx.2)
  exact h₁.prodMk_space (contMDiffOn_pi_space.2 (fun (_ : Fin 1) ↦ h₂))

theorem hirzBlowupInclusion_isEmbedding :
    IsEmbedding (Subtype.val : HirzOneIncidence → P₂ × P₁) := IsEmbedding.subtypeVal

/-- The inclusion into the actual product of projective manifolds
is tangent-injective, using a smooth local ambient retraction. -/
theorem hirzBlowupInclusion_mfderiv_injective (p : HirzOneIncidence) :
    Function.Injective (mfderiv Iₚ Iₐ (Subtype.val : HirzOneIncidence → P₂ × P₁) p) := by
  obtain ⟨⟨i,j⟩,hp⟩ := hirzBlowupDomains_cover p
  let f : HirzOneIncidence → P₂ × P₁ := Subtype.val
  let r : P₂ × P₁ → HirzOneIncidence := hirzBlowupParam i j ∘ hirzBlowupAmbientRead i j
  have he : r ∘ f =ᶠ[𝓝 p] id := by
    filter_upwards [(hirzBlowupDomain_isOpen i j).mem_nhds hp] with q hq
    exact hirzBlowupParam_read q i j hq
  have hr : ContMDiffAt Iₐ Iₚ ∞ r (f p) :=
    (hirzBlowupParam_contMDiff i j).contMDiffAt.comp (f p)
      ((hirzBlowupAmbientRead_contMDiffOn i j _ hp).contMDiffAt
        ((hirzBlowupAmbientDomain_isOpen i j).mem_nhds hp))
  have hc := mfderiv_comp p (hr.mdifferentiableAt (by simp))
    ((hirzBlowupInclusion_contMDiff p).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at hc
  intro u v h
  have h' := congrArg (mfderiv Iₐ Iₚ r (f p)) h
  change ((mfderiv Iₐ Iₚ r (f p)).comp (mfderiv Iₚ Iₐ f p)) u =
    ((mfderiv Iₐ Iₚ r (f p)).comp (mfderiv Iₚ Iₐ f p)) v at h'
  rw [← hc] at h'
  exact h'

end CannasHarness.Delzant.Ch29Hirzebruch
