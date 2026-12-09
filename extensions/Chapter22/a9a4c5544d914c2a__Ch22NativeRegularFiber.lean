import CannasHarness.Ch23NativeManifoldIFT
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Native local fiber coordinates for Cannas HW17(3), p.139/PDF147:b003.
A genuine smooth submersive map near a basepoint admits an actual chart
on the relative fiber, modeled by the kernel of its actual derivative.
The section's intrinsic derivative is exactly the subtype linear map,
not just an abstract identification of equal dimensions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22NativeRegularFiber

variable {D V M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace D M]

/-- One genuine open relative fiber chart, written by smooth maps into
and out of its actual ambient manifold, recording its tangent inclusion. -/
structure LocalFiberPatch (f : M → V) (p : M) (K : Submodule ℝ D) where
  ambient : Set M
  parameters : Set K
  sectionMap : K → M
  readout : M → K
  ambient_open : IsOpen ambient
  ambient_center : p ∈ ambient
  parameters_open : IsOpen parameters
  parameters_zero : 0 ∈ parameters
  section_zero : sectionMap 0 = p
  readout_zero : readout p = 0
  section_smooth : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ sectionMap parameters
  readout_smooth : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,K) ∞ readout ambient
  readout_section : ∀ u ∈ parameters, readout (sectionMap u) = u
  section_image : sectionMap '' parameters = {x | f x = f p} ∩ ambient
  section_derivative :
    (show K →L[ℝ] D from mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) sectionMap 0) = K.subtypeL

/-- Full native relative fiber coordinates from smoothness and exact
surjectivity, by a split derivative and a native real manifold IFT. -/
theorem exists_localFiberPatch [IsManifold 𝓘(ℝ,D) ∞ M] [FiniteDimensional ℝ D]
    (f : M → V) (p : M) (s : Set M) (hs : IsOpen s) (hp : p ∈ s)
    (hf : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ f s)
    (hL : Function.Surjective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,V) f p)) :
    Nonempty (LocalFiberPatch f p
      (show D →L[ℝ] V from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,V) f p).ker) := by
  letI : CompleteSpace D := FiniteDimensional.complete ℝ D
  let L : D →L[ℝ] V := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,V) f p
  let K := L.ker
  obtain ⟨C,hC⟩ := K.exists_isCompl
  let Q : D →L[ℝ] K := (K.projectionOnto C hC).toContinuousLinearMap
  have hQr : Q.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr
    (Submodule.projectionOnto_surjective hC)
  have hQk : Q.toLinearMap.ker = C := Submodule.ker_projectionOnto hC
  have hQLeft (v : K) : Q v.val = v := Submodule.projectionOnto_apply_left hC v
  have hLK : IsCompl L.toLinearMap.ker Q.toLinearMap.ker := hQk.symm ▸ hC
  let A : D ≃L[ℝ] V × K :=
    (LinearMap.equivProdOfSurjectiveOfIsCompl L.toLinearMap Q.toLinearMap
      (LinearMap.range_eq_top.mpr hL) hQr hLK).toContinuousLinearEquiv
  let c := extChartAt 𝓘(ℝ,D) p
  let q₀ : D → K := fun x => Q x - Q (c p)
  let q : M → K := q₀ ∘ c
  let F : M → V × K := fun x => (f x,q x)
  let W := s ∩ c.source
  have hW : IsOpen W := hs.inter (isOpen_extChartAt_source (I := 𝓘(ℝ,D)) p)
  have hc : p ∈ c.source := mem_extChartAt_source p
  have hpW : p ∈ W := ⟨hp,hc⟩
  have hq₀ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,K) ∞ q₀ :=
    (Q.contDiff.sub contDiff_const).contMDiff
  have hOnc : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c c.source := by
    simpa only [c,extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓘(ℝ,D)) (x := p) (n := ∞))
  have hq : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,K) ∞ q c.source := hq₀.comp_contMDiffOn hOnc
  have hF : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,V × K) ∞ F W :=
    (contMDiffOn_prod_module_iff F).mpr
      ⟨hf.mono inter_subset_left,hq.mono inter_subset_right⟩
  have hqDerivative : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,K) q p = Q := by
    have hqD₀ : HasFDerivAt q₀ Q (c p) := Q.hasFDerivAt.sub_const _
    have hcd := (hOnc p hc).contMDiffAt (extChartAt_source_mem_nhds (I := 𝓘(ℝ,D)) p)
    have H := mfderiv_comp p (hq₀.mdifferentiableAt (x := c p) (by simp))
      (hcd.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ,D) 𝓘(ℝ,K) q p =
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,K) q₀ (c p)).comp
        (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (extChartAt 𝓘(ℝ,D) p) p) at H
    rw [mfderiv_eq_fderiv,hqD₀.fderiv,mfderiv_extChartAt_self,ContinuousLinearMap.comp_id] at H
    exact H
  have hFDerivative : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,V × K) F p = L.prod Q := by
    have hfD := ((hf p hp).contMDiffAt (hs.mem_nhds hp)).mdifferentiableAt (by simp)
    have hqAt := (hq p hc).contMDiffAt (extChartAt_source_mem_nhds (I := 𝓘(ℝ,D)) p)
    have hqD := hqAt.mdifferentiableAt (by simp)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (mfderiv_prodMk hfD hqD).trans (by rw [hqDerivative])
  have hA : A.toContinuousLinearMap = mfderiv 𝓘(ℝ,D) 𝓘(ℝ,V × K) F p :=
    (show A.toContinuousLinearMap = L.prod Q from rfl).trans hFDerivative.symm
  obtain ⟨e,he,_hsub,heF,heSmooth,heInverse⟩ :=
    Ch23NativeManifoldIFT.exists_native_local_diffeomorphism F p W hW hpW hF A hA
  let j : K → V × K := fun v => (f p,v)
  let parameters := j ⁻¹' e.target
  let σ : K → M := e.symm ∘ j
  let χ : M → K := fun x => (e x).2
  have hj : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,V × K) ∞ j :=
    (contMDiff_prod_module_iff j).mpr ⟨contMDiff_const,contMDiff_id⟩
  have he₀ : e p = j 0 := by
    rw [heF he]
    change (f p,Q (c p) - Q (c p)) = (f p,0)
    rw [sub_self]
  have hp' : (0 : K) ∈ parameters := by
    change j 0 ∈ e.target
    rw [← he₀]
    exact e.map_source he
  have hσ₀ : σ 0 = p := by
    change e.symm (j 0) = p
    rw [← he₀,e.left_inv he]
  have hχ₀ : χ p = 0 := congrArg Prod.snd he₀
  have hparameters : IsOpen parameters := e.open_target.preimage hj.continuous
  have hσ : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ σ parameters :=
    heInverse.comp hj.contMDiffOn (fun _ h => h)
  have hχ : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,K) ∞ χ e.source :=
    (ContinuousLinearMap.snd ℝ V K).contDiff.contMDiff.comp_contMDiffOn heSmooth
  have hσD : (show K →L[ℝ] D from mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) σ 0) = K.subtypeL := by
    have heD : e.MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,V × K) :=
      ⟨heSmooth.mdifferentiableOn (by simp),heInverse.mdifferentiableOn (by simp)⟩
    have heDerivative : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,V × K) e p = L.prod Q :=
      (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds he) heF).mfderiv_eq.trans hFDerivative
    have hInv := heD.symm_comp_deriv he
    rw [heDerivative] at hInv
    have hEq : mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) σ (0 : K) =
        (mfderiv 𝓘(ℝ,V × K) 𝓘(ℝ,D) e.symm (j 0)).comp
          (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,V × K) j 0) :=
      mfderiv_comp (0 : K) (heD.mdifferentiableAt_symm hp') (hj.mdifferentiableAt (by simp))
    have hj' : HasFDerivAt j (ContinuousLinearMap.inr ℝ V K) (0 : K) := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (f p) (0 : K)).prodMk (hasFDerivAt_id (0 : K))
    rw [mfderiv_eq_fderiv,hj'.fderiv,← he₀] at hEq
    apply ContinuousLinearMap.ext
    intro v
    have hQv : (L.prod Q) v.val = (0,v) := by
      change (L v.val,Q v.val) = (0,v)
      rw [show L v.val = 0 from v.property,hQLeft v]
    have hX := congrArg (fun T : D →L[ℝ] D => T v.val) hInv
    change (mfderiv 𝓘(ℝ,V × K) 𝓘(ℝ,D) e.symm (e p)) ((L.prod Q) v.val) = v.val at hX
    rw [hQv] at hX
    rw [hEq]
    exact hX
  refine ⟨⟨e.source,parameters,σ,χ,e.open_source,he,hparameters,hp',hσ₀,hχ₀,hσ,hχ,
    ?_,?_,hσD⟩⟩
  · intro u hu
    change (e (e.symm (j u))).2 = u
    rw [e.right_inv hu]
  · ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hx : σ u ∈ e.source := e.map_target hu
      refine ⟨?_,hx⟩
      have H := e.right_inv hu
      change e (σ u) = j u at H
      rw [heF hx] at H
      exact congrArg Prod.fst H
    · rintro ⟨hxF,hx⟩
      have heq : j (χ x) = e x := by
        apply Prod.ext
        · change f p = (e x).1
          rw [heF hx]
          exact hxF.symm
        · rfl
      refine ⟨χ x,?_,?_⟩
      · change j (χ x) ∈ e.target
        rw [heq]
        exact e.map_source hx
      · change e.symm (j (χ x)) = x
        rw [heq,e.left_inv hx]

end CannasHarness.Smooth.Ch22NativeRegularFiber
