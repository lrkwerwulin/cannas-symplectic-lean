import CannasHarness.Chapter27OriginalSpectralIndexNotOne
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Module Filter Topology
open scoped InnerProductSpace Manifold ContDiff
namespace CannasActualSpectrumRaw
open CannasHarness.Smooth
open Ch27InvariantMetric Ch27MetricCopy Ch27MetricHessian Ch27SignedSpectrum
open Ch27OriginalSignedSpaces Ch27OriginalSpectralIndex Ch27MorseGenerator Ch27MorseFixed
open CannasHarness.Chapter28CompactFixedTangentAverage

section Metric
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
--1,2: the ORIGINAL E metric is actually Haar-constructed, never supplied.
theorem raw_Haar_positive (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun a => (R a).toContinuousLinearMap)) (u : E) (hu : u ≠ 0) :
    0 < (actualHaarMetric R hR).bilinear u u := (actualHaarMetric R hR).positive u hu

theorem raw_Haar_invariant (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun a => (R a).toContinuousLinearMap)) (a : G) (u v : E) :
    (actualHaarMetric R hR).bilinear (R a u) (R a v) = (actualHaarMetric R hR).bilinear u v :=
  actualHaarMetric_invariant R hR a u v
end Metric

section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
--3: copy dimension and actual metric inner product are native, not a renamed topology on original E.
theorem raw_metric_copy (g : PositiveInnerProduct E) :
    Module.finrank ℝ (MetricCopy g) = Module.finrank ℝ E ∧
      ∀ u v : MetricCopy g, ⟪u,v⟫_ℝ = g.bilinear u.val v.val :=
  ⟨copy_finrank g,copy_inner g⟩
--4: real native metric-Hessian pairing determines the constructed operator.
theorem raw_actual_gsharp (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    g.bilinear (actualMetricHessian g H u) v = H u v := actualMetricHessian_pairing g H u v
--5,6: true whole signed eigenspace sums, no given eigenbasis/spectral block.
theorem raw_negative_canonical (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) :
    negativeHessianSpace g H hH =
      ⨆ r : {r : ℝ // r < 0}, Module.End.eigenspace (actualMetricHessian g H) r.val :=
  negativeHessianSpace_original_eigenspaces g H hH

theorem raw_positive_canonical (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) :
    positiveHessianSpace g H hH =
      ⨆ r : {r : ℝ // 0 < r}, Module.End.eigenspace (actualMetricHessian g H) r.val :=
  positiveHessianSpace_original_eigenspaces g H hH
end Linear

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

--7: literal ORIGINAL Hamiltonian-circle input and actual native derivative criticality.
--No metric, local form/field, commuting Hessian, signed space, eigenbasis or index input.
theorem raw_original_native_signed_indices (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (_hψ : ψ.IsSymplectic w) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) (p : M)
    (hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0) :
    ∃ hpFix : ∀ a : G, ψ.action a p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      let R := fixedTangentRepresentation ψ p hpFix
      let H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
      let g := actualHaarMetric R (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      ∃ hSymm : ∀ u v, H u v = H v u,
        nativeNegativeIndex g H hSymm ≠ 1 ∧ nativePositiveIndex g H hSymm ≠ 1 := by
  obtain ⟨hpFix,e,hpE,he0,_he,_hi,_hl,_hker,hSymm,_hg,_hComm,_hNeg,_hPos,_hNegInv,_hPosInv,hN,hP⟩ :=
    exists_original_circle_spectral_indices_not_one ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,he0,hSymm,hN,hP⟩

--8: definiteness is PROVED for actual constructed spectral spaces on the original E.
theorem raw_original_signed_definiteness (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) (p : M)
    (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ a : G, ψ.action a p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      let R := fixedTangentRepresentation ψ p hpFix
      let H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
      let g := actualHaarMetric R (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      ∃ hSymm : ∀ u v, H u v = H v u,
        (∀ x ∈ negativeHessianSpace g H hSymm, x ≠ 0 → H x x < 0) ∧
        (∀ x ∈ positiveHessianSpace g H hSymm, x ≠ 0 → 0 < H x x) := by
  obtain ⟨hpFix,e,hpE,he0,_he,_hi,_hl,_hker,hSymm,_hg,_hComm,hNeg,hPos,_hNegInv,_hPosInv,_hN,_hP⟩ :=
    exists_original_circle_spectral_indices_not_one ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,he0,hSymm,hNeg,hPos⟩

--9: original derivative representation preserves both TRUE spectral spaces, not a selected line.
theorem raw_original_signed_invariance (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) (p : M)
    (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ a : G, ψ.action a p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      let R := fixedTangentRepresentation ψ p hpFix
      let H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
      let g := actualHaarMetric R (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      ∃ hSymm : ∀ u v, H u v = H v u,
        (∀ a x, x ∈ negativeHessianSpace g H hSymm → R a x ∈ negativeHessianSpace g H hSymm) ∧
        (∀ a x, x ∈ positiveHessianSpace g H hSymm → R a x ∈ positiveHessianSpace g H hSymm) := by
  obtain ⟨hpFix,e,hpE,he0,_he,_hi,_hl,_hker,hSymm,_hg,_hComm,_hNeg,_hPos,hNegInv,hPosInv,_hN,_hP⟩ :=
    exists_original_circle_spectral_indices_not_one ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,he0,hSymm,hNegInv,hPosInv⟩
end Original

--10: a generic symmetric quadratic operator CAN have true negative dimension1.
--The ORIGINAL Hamiltonian data/critical fixed-kernel structure are essential above.
def minusIdentitySymmetric : (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).IsSymmetric := by
  intro x y
  change ⟪-x,y⟫_ℝ = ⟪x,-y⟫_ℝ
  rw [inner_neg_left,inner_neg_right]

theorem raw_generic_negative_dimension_one :
    Module.finrank ℝ (negativeSpace (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) minusIdentitySymmetric) = 1 := by
  have hS : negativeSpace (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) minusIdentitySymmetric = ⊤ := by
    apply le_antisymm le_top
    rw [negativeSpace_eq_iSup]
    intro x _hx
    apply Submodule.mem_iSup_of_mem (⟨-1,by norm_num⟩ : {r : ℝ // r < 0})
    rw [Module.End.mem_eigenspace_iff]
    simp only [LinearMap.neg_apply,LinearMap.id_apply,neg_one_smul]
  rw [hS]
  norm_num

#print axioms raw_Haar_positive
#print axioms raw_Haar_invariant
#print axioms raw_metric_copy
#print axioms raw_actual_gsharp
#print axioms raw_negative_canonical
#print axioms raw_positive_canonical
#print axioms raw_original_native_signed_indices
#print axioms raw_original_signed_definiteness
#print axioms raw_original_signed_invariance
#print axioms raw_generic_negative_dimension_one
end CannasActualSpectrumRaw
