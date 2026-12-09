import CannasHarness.CoordinateKernelComplement
import CannasHarness.ManifoldZeroDiffConstant
import CannasHarness.NativeMomentConvexity

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27NativeMomentUnrestricted
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup Ch27IntegralMomentPullback
open Ch27CoordinateKernelComplement Ch27NativeConnectedSingularFibers Ch27NativeMomentConvexity
open CannasHarness.ManifoldZeroDiffConstant

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [BaireSpace M]

/-- The first two conclusions of the convexity theorem for the actual
unit-period torus: every nonempty fiber is connected, and the image is
convex. No effectiveness assumption is made. -/
theorem actualMomentMap_connectedFibers_convex (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ → ψ.IsSymplectic w →
      (∀ c ∈ range μ, IsConnected (μ ⁻¹' {c})) ∧ Convex ℝ (range μ) := by
  classical
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ
  by_cases hM : Nonempty M
  · let p₀ : M := Classical.choice hM
    let V := TorusVector n
    let D (p : M) : V →L[ℝ] E := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) (fun g ↦ ψ.action g p) 1
    let K : Submodule ℝ V := ⨅ p, (D p).ker
    have hK (x : V) : x ∈ K ↔ ∀ p : M, ψ.fundamental x p = 0 := by
      simp only [K, Submodule.mem_iInf]
      rfl
    obtain ⟨k,idx,_,hA⟩ := exists_coordinate_quotient_equiv n K
    letI := periodOneTorusChartedSpace k
    letI := periodOneTorus_lieGroup k
    let A := coordinateColumns idx
    let J := matrixCLM A
    let Q := LinearEquiv.ofBijective (K.mkQ.comp J.toLinearMap) hA
    let B : V →L[ℝ] TorusVector k := (Q.symm.toLinearMap.comp K.mkQ).toContinuousLinearMap
    have hB (x : V) : x - J (B x) ∈ K := by
      rw [← K.ker_mkQ]
      change K.mkQ (x - J (B x)) = 0
      rw [map_sub, sub_eq_zero]
      change K.mkQ x = Q (Q.symm (K.mkQ x))
      exact (Q.apply_symm_apply _).symm
    let ψ₂ := pullbackAction A ψ
    let μ₂ := pullbackCovector A ∘ μ
    have hm₂ : IsMomentMap ψ₂ w μ₂ := pullbackAction_isMomentMap A ψ w μ hm
    have hψ₂ : ψ₂.IsSymplectic w := pullbackAction_isSymplectic A ψ w hψ
    have heff (x : TorusVector k) (hx : x ≠ 0) : ∃ p : M, ψ₂.fundamental x p ≠ 0 := by
      by_contra! h
      have hzero : ∀ p, ψ.fundamental (J x) p = 0 := by
        intro p
        rw [← pullbackAction_fundamental A ψ p x]
        exact h p
      have hmem : J x ∈ K := (hK _).2 hzero
      have hq : K.mkQ (J x) = 0 := by
        have hi : J x ∈ K.mkQ.ker := by rwa [K.ker_mkQ]
        exact hi
      apply hx
      apply Q.injective
      rw [map_zero]
      exact hq
    let L : (TorusVector k →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ V (TorusVector k) ℝ).flip B
    let C := μ p₀ - L (μ₂ p₀)
    have hrepr (p : M) : μ p = L (μ₂ p) + C := by
      ext x
      let v := x - J (B x)
      let ev : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      let f : M → ℝ := fun q ↦ μ q v
      have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := ev.contDiff.contMDiff.comp hm.smooth
      have hd (q : M) : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f q : E →L[ℝ] ℝ) = 0 := by
        ext u
        have he := hm.hamiltonian v q u
        rw [(hK _).1 (hB x) q] at he
        change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f q : E →L[ℝ] ℝ) u = 0
        change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f q : E →L[ℝ] ℝ) u = (w.form q) ![0,u] at he
        rw [(w.form q).map_coord_zero 0 rfl] at he
        exact he
      have hh : μ p v = μ p₀ v := eq_of_mfderiv_zero f hf hd p p₀
      change μ p (x - J (B x)) = μ p₀ (x - J (B x)) at hh
      rw [map_sub, map_sub] at hh
      change μ p x = μ p (J (B x)) + (μ p₀ x - μ p₀ (J (B x)))
      linarith
    have hsubset : ∀ c ∈ range μ, IsConnected (μ ⁻¹' {c}) := by
      rintro _ ⟨p,rfl⟩
      have hf : μ ⁻¹' {μ p} = μ₂ ⁻¹' {μ₂ p} := by
        ext q
        change μ q = μ p ↔ μ₂ q = μ₂ p
        constructor
        · intro h
          exact congrArg (pullbackCovector A) h
        · intro h
          rw [hrepr q, hrepr p, h]
      rw [hf]
      exact ⟨⟨p,rfl⟩, actualMomentMap_all_fibers_preconnected_infinitesimal k
        ψ₂ w μ₂ hm₂ hψ₂ heff (μ₂ p)⟩
    have hConv : Convex ℝ (range μ₂) := by
      cases k with
      | zero =>
        have he : range μ₂ ⊆ {μ₂ p₀} := by
          rintro _ ⟨p,rfl⟩
          change μ₂ p = μ₂ p₀
          ext x
          have hx : x = 0 := funext fun i ↦ Fin.elim0 i
          rw [hx, map_zero, map_zero]
        have hEq : range μ₂ = {μ₂ p₀} := subset_antisymm he (singleton_subset_iff.mpr (mem_range_self p₀))
        rw [hEq]
        exact convex_singleton _
      | succ r => exact actualMomentMap_convex_range_succ_infinitesimal r ψ₂ w μ₂ hm₂ hψ₂ heff
    let T : (TorusVector k →L[ℝ] ℝ) →ᵃ[ℝ] (V →L[ℝ] ℝ) :=
      L.toLinearMap.toAffineMap + AffineMap.const ℝ _ C
    have him : range μ = T '' range μ₂ := by
      ext c
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨μ₂ p,mem_range_self _,(hrepr p).symm⟩
      · rintro ⟨_,⟨p,rfl⟩,rfl⟩
        exact ⟨p,hrepr p⟩
    exact ⟨hsubset, him.symm ▸ hConv.affine_image T⟩
  · letI : IsEmpty M := not_nonempty_iff.mp hM
    have hr : range μ = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
      rintro c ⟨p,hp⟩
      exact hM ⟨p⟩)
    rw [hr]
    exact ⟨fun c hc ↦ False.elim hc, convex_empty⟩

end CannasHarness.Smooth.Ch27NativeMomentUnrestricted
