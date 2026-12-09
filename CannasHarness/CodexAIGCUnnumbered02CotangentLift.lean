import CannasHarness.CodexAIGCUnnumbered04CotangentChartOverlap
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped ContDiff Manifold
open Filter Topology

namespace CannasHarness.Smooth.Ch02Cotangent

variable {E F G M N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ,G) ∞ P]

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)
local notation "K" => 𝓘(ℝ,G)
local notation "TE" => CotangentBundle E M
local notation "TF" => CotangentBundle F N
local notation "IE" => 𝓘(ℝ,CotangentModel E)
local notation "IF" => 𝓘(ℝ,CotangentModel F)

private theorem ctManifold : IsManifold IE ∞ TE := by
  rw [modelWithCornersSelf_prod]
  exact Bundle.TotalSpace.isManifold (IB := I) (F := E →L[ℝ] ℝ)
    (E := CotangentFiber E M)

private theorem ctProj_smooth : ContMDiff IE I ∞ (fun p : TE ↦ p.proj) := by
  rw [modelWithCornersSelf_prod]
  exact Bundle.contMDiff_proj (CotangentFiber E M)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem ctExt {p q : TE} (h : p.proj = q.proj)
    (hl : (show E →L[ℝ] ℝ from p.snd) = q.snd) : p = q := by
  cases p
  cases q
  cases h
  cases hl
  rfl

theorem cotangentLift_contMDiff (f : M ≃ₘ⟮I,J⟯ N) :
    ContMDiff IE IF ∞ (cotangentLift f) := by
  letI := ctManifold (E := E) (M := M)
  letI := ctManifold (E := F) (M := N)
  intro p
  rw [modelWithCornersSelf_prod (E := F)]
  apply (contMDiffAt_hom_bundle (cotangentLift f)).mpr
  have hproj : ContMDiffAt IE I ∞ (fun p : TE ↦ p.proj) p := ctProj_smooth p
  have hfproj : ContMDiffAt IE J ∞ (fun p : TE ↦ f p.proj) p := f.contMDiffAt.comp p hproj
  refine ⟨hfproj, ?_⟩
  let ξ (q : TE) := ContinuousLinearMap.inCoordinates E (TangentSpace I)
      ℝ (Bundle.Trivial M ℝ) p.proj q.proj p.proj q.proj q.snd
  let D (q : TE) := inTangentCoordinates J I id f.symm (mfderiv J I f.symm)
    (f p.proj) (f q.proj)
  have hξ : ContMDiffAt IE 𝓘(ℝ,E →L[ℝ] ℝ) ∞ ξ p := by
    have hi : ContMDiffAt IE (𝓘(ℝ,E).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞ (fun q : TE ↦ q) p := by
      rw [← modelWithCornersSelf_prod]
      exact contMDiffAt_id
    exact ((contMDiffAt_hom_bundle (fun q : TE ↦ q)).mp hi).2
  have hD : ContMDiffAt IE 𝓘(ℝ,F →L[ℝ] E) ∞ D p := by
    have hh : ContMDiffAt J I ∞ (f.symm : N → M) (f p.proj) := f.symm.contMDiffAt
    have hder : ContMDiffAt J 𝓘(ℝ,F →L[ℝ] E) ∞
        (inTangentCoordinates J I id f.symm (mfderiv J I f.symm) (f p.proj)) (f p.proj) :=
      hh.mfderiv_const (by simp)
    exact hder.comp p hfproj
  refine (hξ.clm_comp hD).congr_of_eventuallyEq ?_
  let e := trivializationAt E (TangentSpace I) p.proj
  have he : ∀ᶠ q : TE in 𝓝 p, q.proj ∈ e.baseSet :=
    hproj.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [he] with q hq
  symm
  change (ξ q).comp (D q) = _
  have hbase : f.symm (f q.proj) = q.proj := f.left_inv _
  have hbase₀ : f.symm (f p.proj) = p.proj := f.left_inv _
  ext u
  let B : F →L[ℝ] F :=
    (trivializationAt F (TangentSpace J) (f p.proj)).symmL ℝ (f q.proj)
  let w : E := (mfderiv J I f.symm (f q.proj)) (B u)
  let e' := trivializationAt E (TangentSpace I) (f.symm (f p.proj))
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ q.proj
      (q.snd (e.symmL ℝ q.proj (e'.continuousLinearMapAt ℝ (f.symm (f q.proj)) w))) =
    (Bundle.Trivial.trivialization N ℝ).continuousLinearMapAt ℝ (f q.proj) (q.snd w)
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.continuousLinearMapAt_trivialization]
  have he' : (show E →L[ℝ] E from e'.continuousLinearMapAt ℝ (f.symm (f q.proj))) =
      e.continuousLinearMapAt ℝ q.proj :=
    congrArg₂ (fun a b : M ↦ (show E →L[ℝ] E from
      (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ b)) hbase₀ hbase
  exact (congrArg (fun A : E →L[ℝ] E ↦ q.snd (e.symmL ℝ q.proj (A w))) he').trans
    (congrArg q.snd (e.symmL_continuousLinearMapAt hq w))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem cotangentLift_symm_leftInverse (f : M ≃ₘ⟮I,J⟯ N) :
    Function.LeftInverse (cotangentLift f.symm) (cotangentLift f) := by
  intro p
  apply ctExt (f.left_inv p.proj)
  have h := mfderiv_comp (f := (f : M → N)) (g := (f.symm : N → M)) p.proj
    (f.symm.mdifferentiable (by simp) (f p.proj)) (f.mdifferentiable (by simp) p.proj)
  have hfun : (f.symm : N → M) ∘ f = id := funext f.left_inv
  rw [hfun, mfderiv_id] at h
  change (p.snd.comp (mfderiv J I f.symm (f p.proj))).comp
    (mfderiv I J f (f.symm (f p.proj))) = p.snd
  rw [show f.symm (f p.proj) = p.proj from f.left_inv _]
  ext u
  exact congrArg (fun A : E →L[ℝ] E ↦ p.snd (A u)) h.symm

def cotangentLiftDiffeomorph (f : M ≃ₘ⟮I,J⟯ N) : TE ≃ₘ⟮IE,IF⟯ TF where
  toEquiv :=
    ⟨cotangentLift f, cotangentLift f.symm, cotangentLift_symm_leftInverse f,
      cotangentLift_symm_leftInverse f.symm⟩
  contMDiff_toFun := cotangentLift_contMDiff f
  contMDiff_invFun := cotangentLift_contMDiff f.symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem cotangentLift_injective :
    Function.Injective (cotangentLift (E := E) (F := F) (M := M) (N := N)) := by
  intro f g h
  ext x
  have h' := congrArg (fun k : TE → TF ↦ (k ⟨x,0⟩).proj) h
  exact h'

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
  [IsManifold 𝓘(ℝ,G) ∞ P] in
theorem cotangentLift_trans (f : M ≃ₘ⟮I,J⟯ N) (g : N ≃ₘ⟮J,K⟯ P) :
    cotangentLift (f.trans g) = cotangentLift g ∘ cotangentLift f := by
  funext p
  refine ctExt (E := G) (M := P) (p := cotangentLift (f.trans g) p)
    (q := (cotangentLift g ∘ cotangentLift f) p) rfl ?_
  have h := mfderiv_comp (f := (g.symm : P → N)) (g := (f.symm : N → M)) (g (f p.proj))
    (f.symm.mdifferentiable (by simp) (g.symm (g (f p.proj))))
    (g.symm.mdifferentiable (by simp) (g (f p.proj)))
  change p.snd.comp (mfderiv K I ((f.symm : N → M) ∘ g.symm) (g (f p.proj))) =
    (p.snd.comp (mfderiv J I f.symm (f p.proj))).comp (mfderiv K J g.symm (g (f p.proj)))
  rw [h, show g.symm (g (f p.proj)) = f p.proj from g.left_inv _, ContinuousLinearMap.comp_assoc]
  rfl

theorem cotangentLift_preservesTautological (f : M ≃ₘ⟮I,J⟯ N) :
    cotangentLiftPreservesTautologicalStatement f := by
  letI := ctManifold (E := E) (M := M)
  letI := ctManifold (E := F) (M := N)
  let πE (p : TE) := p.proj
  let πF (q : TF) := q.proj
  let L := cotangentLift f
  have hπE : ContMDiff IE I ∞ πE := ctProj_smooth
  have hπF : ContMDiff IF J ∞ πF := ctProj_smooth
  have hL : ContMDiff IE IF ∞ L := cotangentLift_contMDiff f
  have heq : πF ∘ L = (f : M → N) ∘ πE := rfl
  unfold cotangentLiftPreservesTautologicalStatement
  funext p
  have hd₁ := mfderiv_comp (f := L) (g := πF) p
    (hπF.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp))
  have hd₂ := mfderiv_comp (f := πE) (g := (f : M → N)) p
    (f.contMDiff.mdifferentiableAt (by simp)) (hπE.mdifferentiableAt (by simp))
  have hd : (mfderiv IF J πF (L p)).comp (mfderiv IE IF L p) =
      (mfderiv I J f p.proj).comp (mfderiv IE I πE p) :=
    hd₁.symm.trans ((congrArg (fun g : TE → N ↦ (show CotangentModel E →L[ℝ] F from mfderiv IE J g p)) heq).trans hd₂)
  have hinv := mfderiv_comp (f := (f : M → N)) (g := (f.symm : N → M)) p.proj
    (f.symm.mdifferentiable (by simp) (f p.proj)) (f.mdifferentiable (by simp) p.proj)
  rw [show (f.symm : N → M) ∘ f = id from funext f.left_inv, mfderiv_id] at hinv
  ext v
  change p.snd (mfderiv J I f.symm (f p.proj)
    (mfderiv IF J πF (L p) (mfderiv IE IF L p (v 0)))) = p.snd (mfderiv IE I πE p (v 0))
  have hdp := congrArg (fun C : CotangentModel E →L[ℝ] F ↦ C (v 0)) hd
  change mfderiv IF J πF (L p) (mfderiv IE IF L p (v 0)) =
    mfderiv I J f p.proj (mfderiv IE I πE p (v 0)) at hdp
  rw [hdp]
  exact congrArg (fun C : E →L[ℝ] E ↦ p.snd (C (mfderiv IE I πE p (v 0)))) hinv.symm

#print axioms cotangentLift_preservesTautological
#print axioms cotangentLift_contMDiff
#print axioms cotangentLift_symm_leftInverse
#print axioms cotangentLiftDiffeomorph
#print axioms cotangentLift_injective
#print axioms cotangentLift_trans
end CannasHarness.Smooth.Ch02Cotangent
