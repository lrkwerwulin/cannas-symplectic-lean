import CannasHarness.NativeFlatNormalMinimum
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.NativeMomentMinimum

open NativeFlatNormalMinimum NativeHessianMinimum NativeGlobalScalarMinimum NativeLocalConeGlobal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M]

/-- The exact downstream interface for the flattened critical locus:
true criticality along the flat slice, and nondegeneracy of the actual
coordinate Hessian in normal directions. The submodules may vary with x. -/
def HasFlatCriticalChart (f : M → ℝ) (x : M) : Prop :=
  ∃ (K N : Submodule ℝ E) (e : OpenPartialHomeomorph M (K × N)),
    x ∈ e.source ∧ e x = 0 ∧
    ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) 2 (e.symm : K × N → M) e.target ∧
    (∀ k : K, (k,0) ∈ e.target →
      (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (e.symm (k,0))) = 0) ∧
    (∀ v : N, (∀ w : N, fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 (0,v) (0,w) = 0) → v = 0)

omit [IsManifold 𝓘(ℝ,E) 2 M] in
theorem flat_chart_derivative_zero (f : M → ℝ) (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f)
    (K N : Submodule ℝ E) (e : OpenPartialHomeomorph M (K × N))
    (he : ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) 2 (e.symm : K × N → M) e.target)
    (k : K) (hk : (k,0) ∈ e.target)
    (hz : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (e.symm (k,0))) = 0) :
    fderiv ℝ (f ∘ e.symm) (k,0) = 0 := by
  have h := mfderiv_comp (k,0) (hf (e.symm (k,0)))
    (((he (k,0) hk).contMDiffAt (e.open_target.mem_nhds hk)).mdifferentiableAt (by decide))
  rw [mfderiv_eq_fderiv] at h
  let C : K × N →L[ℝ] E := mfderiv 𝓘(ℝ,K × N) 𝓘(ℝ,E) e.symm (k,0)
  change fderiv ℝ (f ∘ e.symm) (k,0) =
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (e.symm (k,0))).comp C at h
  exact h.trans ((congrArg (fun L : E →L[ℝ] ℝ => L.comp C) hz).trans (ContinuousLinearMap.zero_comp _))

theorem eventually_not_localMin_of_regular (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 f) (x : M)
    (hx : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x) ≠ 0) :
    ∀ᶠ y in 𝓝 x, ¬ IsLocalMin f y := by
  let c := chartAt E x
  have hsrc : x ∈ c.source := mem_chart_source E x
  have htgt := c.map_source hsrc
  have hsym := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := 2) (x := x))
  have hcoord : ContDiffOn ℝ 2 (f ∘ c.symm) c.target :=
    (hf.comp_contMDiffOn hsym).contDiffOn
  have h' : fderiv ℝ (f ∘ c.symm) (c x) ≠ 0 := by
    intro hz
    apply hx
    have hm := mfderiv_comp_of_eq (hf.mdifferentiable (by decide) x)
      ((mdifferentiable_chart (I := 𝓘(ℝ,E)) x).mdifferentiableAt_symm htgt)
      (c.left_inv hsrc)
    rw [mfderiv_eq_fderiv,c.left_inv hsrc,hz] at hm
    let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c x)
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x
    let A : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x
    have he : C.comp D = ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_chart (I := 𝓘(ℝ,E)) x).symm_comp_deriv hsrc
    change (0 : E →L[ℝ] ℝ) = A.comp C at hm
    have hh := congrArg (fun L : E →L[ℝ] ℝ => L.comp D) hm
    rw [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_assoc,he,
      ContinuousLinearMap.comp_id] at hh
    exact hh.symm
  have hn := eventually_not_localMin_chart (f ∘ c.symm) c.open_target hcoord htgt (Or.inl h')
  filter_upwards [(c.continuousAt hsrc).eventually hn, c.open_source.mem_nhds hsrc] with y hy hys
  exact fun hm => hy ((localMin_chart_iff f c hys).2 hm)

theorem closed_localMin_of_flat_critical_charts [FiniteDimensional ℝ E] (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 f)
    (hflat : ∀ x, (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x) = 0 →
      HasFlatCriticalChart (E := E) f x) :
    IsClosed {x : M | IsLocalMin f x} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hoc : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x) = 0
  · obtain ⟨K,N,e,he,hc,hs,hz,hnd⟩ := hflat x hoc
    haveI : FiniteDimensional ℝ N := inferInstance
    have hs' : ContDiffOn ℝ 2 (f ∘ e.symm) e.target := (hf.comp_contMDiffOn hs).contDiffOn
    exact eventually_not_localMin_of_flat_chart f x e he hc hs'
      (fun k hk => flat_chart_derivative_zero f (hf.mdifferentiable (by decide)) K N e hs k hk (hz k hk))
      hnd hx
  · exact eventually_not_localMin_of_regular f hf x hoc

theorem scalar_global_min_of_flat_critical_charts [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 f)
    (hflat : ∀ x, (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x) = 0 →
      HasFlatCriticalChart (E := E) f x)
    (hconn : ∀ a, IsPreconnected (f ⁻¹' ({a} : Set ℝ)))
    (x : M) (hx : IsLocalMin f x) : ∀ y, f x ≤ f y := by
  apply global_min_of_fibers f hf.continuous hconn _ x hx
  intro a
  convert (closed_localMin_of_flat_critical_charts f hf hflat).preimage
    (continuous_subtype_val : Continuous (Subtype.val : f ⁻¹' ({a} : Set ℝ) → M)) using 1
  ext ⟨y,hy⟩
  have hy' : f y = a := hy
  change y ∈ interior (f ⁻¹' Ici a) ↔ IsLocalMin f y
  rw [mem_interior_iff_mem_nhds,← hy']
  rfl


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The moment-image reduction now needs scalar level connectedness and
the local flat chart data, rather than a separate unproved assumption
that scalar local minima are global. The local cones of the image are
still geometric inputs. -/
theorem convex_and_open_of_flat_scalar_moments_and_cones
    [FiniteDimensional ℝ E] [PreconnectedSpace M] [CompactSpace M]
    (μ : M → F) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) 2 μ)
    (hflat : ∀ (l : F →L[ℝ] ℝ) (x : M),
      (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (l ∘ μ) x) = 0 →
      HasFlatCriticalChart (E := E) (l ∘ μ) x)
    (hconn : ∀ (l : F →L[ℝ] ℝ) a, IsPreconnected ((l ∘ μ) ⁻¹' ({a} : Set ℝ)))
    (C : M → Set F) (hc : ∀ x, Convex ℝ (C x)) (hcc : ∀ x, IsClosed (C x))
    (h0 : ∀ x, 0 ∈ C x)
    (hs : ∀ x (t : ℝ), 0 ≤ t → ∀ v ∈ C x, t • v ∈ C x)
    (hnear : ∀ x, ∀ᶠ y in 𝓝 x, μ y - μ x ∈ C x)
    (hgerm : coneNeighborhoodImage μ C) :
    Convex ℝ (range μ) ∧ IsOpenMap (rangeFactorization μ) := by
  refine convex_and_open_of_closed_cone_germs μ C (isCompact_range hμ.continuous).isClosed
    hc hcc h0 hs hnear hgerm ?_
  intro l x hx
  exact scalar_global_min_of_flat_critical_charts (l ∘ μ) (l.contDiff.contMDiff.comp hμ)
    (hflat l) (hconn l) x hx

end CannasHarness.NativeMomentMinimum
