import CannasHarness.CodexAIGCChapter27CP2Diagonal
import CannasHarness.CodexAIGCUnnumbered27CP1SmoothRotation
import CannasHarness.CodexAIGCUnnumbered24ResidualForm
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! §27.3 PDF180:b004: true affine chart rotation and smoothness on the
native CP² atlas, for the literal product of the two Circle manifolds. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace CannasHarness.Smooth.Ch27CP2Moment
open Ch15ProjectiveCharts
local notation "X" => Ch15Chart 2
local notation "P" => CP 2
local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "I" => 𝓘(ℝ,X)
local notation "J" => 𝓘(ℝ,C)
local notation "T" => (ModelWithCorners.prod 𝓘(ℝ,C) 𝓘(ℝ,C))
local notation "S" => (ModelWithCorners.prod T I)

private theorem cp2Pivot_memAtlas (i : Fin 3) :
    affinePartialHomeomorph i ∈ IsManifold.maximalAtlas I ∞ P :=
  IsManifold.subset_maximalAtlas ⟨i,rfl⟩

private theorem cp2FromAffine_contMDiff (i : Fin 3) : ContMDiff I I ∞ (fromAffine i) :=
  contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas (cp2Pivot_memAtlas i))

/-- Rotation in each actual projective chart divides by the phase of the
chosen pivot (which is always nonzero). -/
def affineRotate (i : Fin 3) (g : PhaseTorus) (z : X) : X :=
  WithLp.toLp 2 (fun j : Fin 2 =>
    ((phase g (i.succAbove j) : ℂ) / (phase g i : ℂ)) * z j)

theorem rotate_fromAffine (i : Fin 3) (g : PhaseTorus) (z : X) :
    rotate g (fromAffine i z) = fromAffine i (affineRotate i g z) := by
  unfold fromAffine
  rw [rotate_mk,Projectivization.mk_eq_mk_iff' ℂ]
  refine ⟨(phase g i : ℂ),?_⟩
  funext j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · change (phase g i : ℂ) * homogeneousRepresentative i (affineRotate i g z) i =
      (phase g i : ℂ) * homogeneousRepresentative i z i
    rw [homogeneousRepresentative_pivot,homogeneousRepresentative_pivot]
  · change (phase g i : ℂ) * homogeneousRepresentative i (affineRotate i g z) (i.succAbove k) =
      (phase g (i.succAbove k) : ℂ) * homogeneousRepresentative i z (i.succAbove k)
    rw [homogeneousRepresentative_succAbove,homogeneousRepresentative_succAbove]
    change (phase g i : ℂ) * (((phase g (i.succAbove k) : ℂ) / (phase g i : ℂ)) * z k) =
      (phase g (i.succAbove k) : ℂ) * z k
    field_simp [Circle.coe_ne_zero (phase g i)]

private theorem phase_contMDiff (i : Fin 3) :
    ContMDiff T 𝓘(ℝ,ℂ) ∞ (fun g : PhaseTorus => (phase g i : ℂ)) := by
  letI : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'
  have hc : ContMDiff J 𝓘(ℝ,ℂ) ∞ (fun g : Circle => (g : ℂ)) := contMDiff_coe_sphere
  fin_cases i
  · exact contMDiff_const
  · exact hc.comp contMDiff_fst
  · exact hc.comp contMDiff_snd

/-- Joint smoothness of the actual diagonal action on all of CP². -/
theorem rotate_contMDiff :
    ContMDiff S I ∞ (fun gp : PhaseTorus × P => rotate gp.1 gp.2) := by
  rintro ⟨g,p⟩
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  have hchart : ContMDiffAt I I ∞ (affineCoordinates i) p :=
    contMDiffAt_of_mem_maximalAtlas (cp2Pivot_memAtlas i) hi
  have hcoords := hchart.comp (g,p) (contMDiff_snd.contMDiffAt :
    ContMDiffAt S I ∞ (@Prod.snd PhaseTorus P) (g,p))
  let F (q : PhaseTorus × P) : Fin 2 → ℂ :=
    fun j => ((phase q.1 (i.succAbove j) : ℂ) / (phase q.1 i : ℂ)) * affineCoordinates i q.2 j
  have hF (j : Fin 2) : ContMDiffAt S 𝓘(ℝ,ℂ) ∞ (fun q => F q j) (g,p) := by
    have hproj : ContMDiff S T ∞ (@Prod.fst PhaseTorus P) := contMDiff_fst
    have h1 := ((phase_contMDiff (i.succAbove j)).comp hproj).contMDiffAt (x := (g,p))
    have h2 := ((phase_contMDiff i).comp hproj).contMDiffAt (x := (g,p))
    have hc : ContMDiffAt S 𝓘(ℝ,ℂ) ∞ (fun q : PhaseTorus × P => affineCoordinates i q.2 j) (g,p) :=
      ((contDiff_piLp_apply (𝕜 := ℝ) (i := j) 2 :
        ContDiff ℝ ∞ (fun z : X => z j)).contMDiff.contMDiffAt).comp (g,p) hcoords
    have h2c := Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp (g,p) h2
    have he : (fun q : PhaseTorus × P => F q j) =
        fun q => ((phase q.1 (i.succAbove j) : ℂ) *
          Complex.conjCLE (phase q.1 i : ℂ)) * affineCoordinates i q.2 j := by
      funext q
      change ((phase q.1 (i.succAbove j) : ℂ) / (phase q.1 i : ℂ)) * affineCoordinates i q.2 j = _
      rw [div_eq_mul_inv, Complex.conjCLE_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    rw [he]
    have hm : ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ) ∞ (fun q : ℂ × ℂ => q.1 * q.2) :=
      (contDiff_fst.mul contDiff_snd).contMDiff
    exact hm.contMDiffAt.comp (g,p)
      ((hm.contMDiffAt.comp (g,p) (h1.prodMk_space h2c)).prodMk_space hc)
  have hFp : ContMDiffAt S 𝓘(ℝ,Fin 2 → ℂ) ∞ F (g,p) :=
    contMDiffAt_pi_space.mpr hF
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm
  have hLoc : ContMDiffAt S I ∞
      (fun q : PhaseTorus × P => fromAffine i (affineRotate i q.1 (affineCoordinates i q.2))) (g,p) :=
    (cp2FromAffine_contMDiff i).contMDiffAt.comp (g,p)
      (L.contDiff.contMDiff.contMDiffAt.comp (g,p) hFp)
  apply hLoc.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((affinePartialHomeomorph i).open_source.mem_nhds hi)] with q hq
  rw [← rotate_fromAffine, fromAffine_affineCoordinates i q.2 hq]

/-- Exact printed coordinate functions evaluated in each native affine chart. -/
theorem momentCoordinates_fromAffine (i : Fin 3) (z : X) :
    let v := homogeneousRepresentative i z
    momentCoordinates (fromAffine i z) =
      (-(1/2 : ℝ) * (‖v 1‖^2 / (‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2)),
       -(1/2 : ℝ) * (‖v 2‖^2 / (‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2))) :=
  momentCoordinates_mk _ _

private theorem homogeneousSquare_smooth (i j : Fin 3) :
    ContDiff ℝ ∞ (fun z : X => ‖homogeneousRepresentative i z j‖^2) := by
  let f (z : X) := homogeneousRepresentative i z j
  have hf : ContDiff ℝ ∞ f := (homogeneousRepresentative_contDiff (r := ∞) i j).restrict_scalars ℝ
  have he : (fun z => ‖f z‖^2) = fun z => (f z).re^2 + (f z).im^2 := by
    funext z
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [he]
  exact ((Complex.reCLM.contDiff.comp hf).pow 2).add ((Complex.imCLM.contDiff.comp hf).pow 2)

theorem momentCoordinates_fromAffine_contDiff (i : Fin 3) :
    ContDiff ℝ ∞ (fun z : X => momentCoordinates (fromAffine i z)) := by
  let u (j : Fin 3) (z : X) := ‖homogeneousRepresentative i z j‖^2
  let D (z : X) := u 0 z + u 1 z + u 2 z
  have hu (j : Fin 3) : ContDiff ℝ ∞ (u j) := homogeneousSquare_smooth i j
  have hD : ContDiff ℝ ∞ D := ((hu 0).add (hu 1)).add (hu 2)
  have hn (z : X) : D z ≠ 0 := by
    have hp : u i z = 1 := by simp [u]
    have h0 : 0 ≤ u 0 z := sq_nonneg _
    have h1 : 0 ≤ u 1 z := sq_nonneg _
    have h2 : 0 ≤ u 2 z := sq_nonneg _
    change u 0 z + u 1 z + u 2 z ≠ 0
    fin_cases i
    · change u 0 z = 1 at hp; linarith
    · change u 1 z = 1 at hp; linarith
    · change u 2 z = 1 at hp; linarith
  have h := ((contDiff_const (c := -(1/2 : ℝ))).mul ((hu 1).div hD hn)).prodMk
      ((contDiff_const (c := -(1/2 : ℝ))).mul ((hu 2).div hD hn))
  have he : (fun z : X => momentCoordinates (fromAffine i z)) =
      fun z => (-(1/2 : ℝ) * (u 1 z / D z), -(1/2 : ℝ) * (u 2 z / D z)) :=
    funext (momentCoordinates_fromAffine i)
  rw [he]
  exact h

/-- Both printed moment coordinates are smooth on the literal CP² atlas. -/
theorem momentCoordinates_contMDiff : ContMDiff I 𝓘(ℝ,ℝ × ℝ) ∞ momentCoordinates := by
  intro p
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  have hc : ContMDiffAt I I ∞ (affineCoordinates i) p :=
    contMDiffAt_of_mem_maximalAtlas (cp2Pivot_memAtlas i) hi
  have hd := ((momentCoordinates_fromAffine_contDiff i).contMDiff.contMDiffAt).comp p hc
  apply hd.congr_of_eventuallyEq
  filter_upwards [(affinePartialHomeomorph i).open_source.mem_nhds hi] with q hq
  change momentCoordinates q = momentCoordinates (fromAffine i (affineCoordinates i q))
  rw [fromAffine_affineCoordinates i q hq]


open Ch16ProjectiveFSDescent Ch16LocalFSKahler

private theorem cp2FromAffine_tangent_surjective (i : Fin 3) (z : X) :
    Function.Surjective (mfderiv I I (fromAffine i) z) := by
  let p := fromAffine i z
  have hp : p ∈ affineDomain i := fromAffine_mem i z
  have hChart : ContMDiffAt I I ∞ (affineCoordinates i) p :=
    contMDiffAt_of_mem_maximalAtlas (cp2Pivot_memAtlas i) hp
  have hsec : (fromAffine i ∘ affineCoordinates i) =ᶠ[nhds p] id := by
    filter_upwards [(affinePartialHomeomorph i).open_source.mem_nhds hp] with y hy
    exact fromAffine_affineCoordinates i y hy
  have h := ch24_surjective_mfderiv_of_localSection
    ((cp2FromAffine_contMDiff i).mdifferentiableAt (by simp))
    (hChart.mdifferentiableAt (by simp)) hsec
  change Function.Surjective (mfderiv I I (fromAffine i) (affineCoordinates i (fromAffine i z))) at h
  rwa [affineCoordinates_fromAffine] at h

set_option backward.isDefEq.respectTransparency false in
/-- Exact reduction of the scalar Hamiltonian differential condition in the
book's convention dH = ι_X ω to the native FS chart formula. This does not
assert the local algebra for the actual angular generator. -/
theorem cp2FS_momentChart_iff (i : Fin 3) (z A : X) (f : P → ℝ)
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    (∀ v : TangentSpace I (fromAffine i z),
      mfderiv I 𝓘(ℝ,ℝ) f (fromAffine i z) v =
        Form.eval₂ projectiveFSForm (fromAffine i z) (mfderiv I I (fromAffine i) z A) v) ↔
    (∀ u : X, fderiv ℝ (f ∘ fromAffine i) z u = localFSRealForm z ![A,u]) := by
  let p := fromAffine i z
  let du : X →L[ℝ] X := mfderiv I I (fromAffine i) z
  let df : X →L[ℝ] ℝ := mfderiv I 𝓘(ℝ,ℝ) f p
  let w : X [⋀^Fin 2]→L[ℝ] ℝ := projectiveFSForm p
  have hd : fderiv ℝ (f ∘ fromAffine i) z = df.comp du := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z (hf.mdifferentiableAt (by simp))
      ((cp2FromAffine_contMDiff i).mdifferentiableAt (by simp))
  have hform (u : X) : localFSRealForm z ![A,u] = w ![du A,du u] := by
    have h := congrFun (projectiveFSForm_pullback_affine i) z
    have hh := congrArg (fun B : X [⋀^Fin 2]→L[ℝ] ℝ => B ![A,u]) h
    change w (fun j : Fin 2 => du (![A,u] j)) = localFSRealForm z ![A,u] at hh
    have he : (fun j : Fin 2 => du (![A,u] j)) = ![du A,du u] := by
      funext j
      fin_cases j <;> rfl
    rw [he] at hh
    exact hh.symm
  constructor
  · intro h u
    rw [hd,hform]
    exact h (du u)
  · intro h v
    obtain ⟨u,rfl⟩ := cp2FromAffine_tangent_surjective i z v
    have he := h u
    rw [hd,hform] at he
    exact he

#print axioms rotate_fromAffine
#print axioms rotate_contMDiff
#print axioms momentCoordinates_fromAffine_contDiff
#print axioms momentCoordinates_contMDiff
#print axioms cp2FS_momentChart_iff
end CannasHarness.Smooth.Ch27CP2Moment
