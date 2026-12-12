import CannasHarness.Chapter09NormalCotangentBook
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasTheorem91IndependentGate
open CannasHarness.Smooth
open Ch09NativeNormalFiber Ch09NormalBundleMaps Ch09NormalBundleTopology Ch09NormalLiftCharts
open Ch09NormalLocalRetraction Ch09NormalCotangentComplete
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "IZ" => ModelWithCorners.prod IF (ModelWithCorners.prod IE IE)

theorem raw_canonical (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) : lagrangianNormalCotangentStatement S g w :=
  theorem_9_1 S g w

/-- The only geometric inputs are the actual smooth native metric,
symplectic form, embedded submanifold, zero pullback and half dimension.
No tubular chart, atlas, inverse, normal splitting or immersion is supplied. -/
theorem raw_original_data (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M)
    (hRestr : (Form.pullback (E := F) (F := E) S.inclusion w.form : Form F N 2)=0)
    (hdim : 2*Module.finrank ℝ F=Module.finrank ℝ E) :
    ∃ a : ChartedSpace E (OrthogonalNormalBundle S g),
      letI := a
      ∃ _ : IsManifold IE ∞ (OrthogonalNormalBundle S g),
        IsOrthogonalNormalAtlas S g ∧
        ∃ e : OrthogonalNormalBundle S g ≃ₘ⟮IE,IC⟯ CotangentBundle F N,
          ∀ (p : N) (v : orthogonalNormalFiber S g p),
            (e (orthogonalNormalPoint p v)).proj=p ∧
            ∀ u : F, (e (orthogonalNormalPoint p v)).snd u=
              Form.eval₂ w.form (S.inclusion p) v.1 (mfderiv IF IE S.inclusion p u) := by
  obtain ⟨a,h⟩ := theorem_9_1 S g w ⟨hRestr,hdim⟩
  letI := a
  obtain ⟨hm,hA,e,L,hp⟩ := h
  letI := hm
  refine ⟨a,hm,hA,e,?_⟩
  intro p v
  rw [(hp p v).1]
  exact ⟨rfl,(hp p v).2⟩

omit [T2Space M] in
theorem raw_literal_quotient_pairing (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) (v : E) (u : F) :
    quotientCotangent S w hLag p (Submodule.Quotient.mk v) u=
      Form.eval₂ w.form (S.inclusion p) v (mfderiv IF IE S.inclusion p u) :=
  quotientCotangent_mk S w hLag p v u

omit [T2Space M] in
theorem raw_metric_normal_pairing (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) (v : orthogonalNormalFiber S g p) (u : F) :
    normalCotangent S g w hLag p v u=
      Form.eval₂ w.form (S.inclusion p) v.1 (mfderiv IF IE S.inclusion p u) :=
  normalCotangent_apply S g w hLag p v u

omit [T2Space M] in
theorem raw_actual_inverse_pair (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    (∀ n : OrthogonalNormalBundle S g, ofCotangent S g w hLag (toCotangent S g w hLag n)=n) ∧
      (∀ z : CotangentBundle F N, toCotangent S g w hLag (ofCotangent S g w hLag z)=z) :=
  ⟨of_toCotangent S g w hLag,to_ofCotangent S g w hLag⟩

theorem raw_native_inclusion_smooth (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    ContMDiff IE IZ ∞ (Subtype.val : OrthogonalNormalBundle S g → N × TangentBundle IE M) :=
  native_inclusion_smooth S g w hLag

theorem raw_native_inclusion_injective (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    ∀ n : OrthogonalNormalBundle S g,
      Function.Injective (mfderiv IE IZ
        (Subtype.val : OrthogonalNormalBundle S g → N × TangentBundle IE M) n) :=
  native_inclusion_injective_mfderiv S g w hLag

theorem raw_native_projection (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    ContMDiff IE IF ∞ (fun n : OrthogonalNormalBundle S g => n.1.1) :=
  native_projection_smooth S g w hLag

theorem raw_forward_smooth (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    ContMDiff IE IC ∞ (toCotangent S g w hLag) := by
  letI := nativeAtlas S g w hLag
  exact (nativeDiffeomorph S g w hLag).contMDiff

theorem raw_inverse_smooth (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    letI := nativeAtlas S g w hLag
    ContMDiff IC IE ∞ (ofCotangent S g w hLag) := by
  letI := nativeAtlas S g w hLag
  exact (nativeDiffeomorph S g w hLag).symm.contMDiff

theorem raw_original_topologies (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    Continuous (toCotangent S g w hLag) ∧ Continuous (ofCotangent S g w hLag) :=
  ⟨toCotangent_continuous S g w hLag,ofCotangent_continuous S g w hLag⟩

theorem raw_inverse_ambient_smooth (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    ContMDiff IC IZ ∞ (ambientLift S g w hLag) := ambientLift_smooth S g w hLag

omit [T2Space M] in
theorem raw_quotient_metric_commutes (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) (x : E ⧸ tangentImage S p) :
    normalCotangent S g w hLag p (quotientNormal S g p x)=quotientCotangent S w hLag p x :=
  normalCotangent_quotient S g w hLag p x

omit [T2Space M] in
theorem raw_quotient_well_defined (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N)
    (v₀ v₁ : E) (hv : v₀-v₁∈tangentImage S p) :
    quotientCotangent S w hLag p (Submodule.Quotient.mk v₀)=
      quotientCotangent S w hLag p (Submodule.Quotient.mk v₁) :=
  congrArg (quotientCotangent S w hLag p) ((Submodule.Quotient.eq _).mpr hv)

omit [T2Space M] in
/-- The immersion witness is constructed from the original inputs. -/
theorem raw_constructed_local_retraction (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (n : OrthogonalNormalBundle S g) :
    ∃ Γ : N × TangentBundle IE M → CotangentBundle F N,
      ContMDiffAt IZ IC ∞ Γ n.1 ∧
        Γ ∘ (Subtype.val : OrthogonalNormalBundle S g → N × TangentBundle IE M)
          =ᶠ[𝓝 n] toCotangent S g w hLag :=
  ⟨extension S w n.1.1,extension_smoothAt S w n.1 n.2.1,extension_germ S g w hLag n⟩

theorem raw_zero_section (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) :
    letI := nativeAtlas S g w hLag
    nativeDiffeomorph S g w hLag (orthogonalNormalPoint p 0)=
      (⟨p,0⟩ : CotangentBundle F N) := by
  change toCotangent S g w hLag (orthogonalNormalPoint p 0)=_
  rw [toCotangent_point,map_zero]


/-- Literal book input: no auxiliary metric is supplied. -/
theorem raw_no_supplied_metric [SecondCountableTopology M] (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M)
    (hRestr : (Form.pullback (E := F) (F := E) S.inclusion w.form : Form F N 2)=0)
    (hdim : 2*Module.finrank ℝ F=Module.finrank ℝ E) :
    ∃ (g : SmoothRiemannianMetric E M)
      (a : ChartedSpace E (OrthogonalNormalBundle S g)),
      letI := a
      ∃ _ : IsManifold IE ∞ (OrthogonalNormalBundle S g),
        IsOrthogonalNormalAtlas S g ∧
        ∃ e : OrthogonalNormalBundle S g ≃ₘ⟮IE,IC⟯ CotangentBundle F N,
          ∀ (p : N) (v : orthogonalNormalFiber S g p),
            (e (orthogonalNormalPoint p v)).proj=p ∧
            ∀ u : F, (e (orthogonalNormalPoint p v)).snd u=
              Form.eval₂ w.form (S.inclusion p) v.1 (mfderiv IF IE S.inclusion p u) := by
  obtain ⟨g,a,h⟩ := Ch09NormalCotangentBook.theorem_9_1_without_supplied_metric S w ⟨hRestr,hdim⟩
  letI := a
  obtain ⟨hm,hA,e,L,hp⟩ := h
  letI := hm
  refine ⟨g,a,hm,hA,e,?_⟩
  intro p v
  rw [(hp p v).1]
  exact ⟨rfl,(hp p v).2⟩

#print axioms raw_no_supplied_metric

#print axioms raw_canonical
#print axioms raw_original_data
#print axioms raw_literal_quotient_pairing
#print axioms raw_metric_normal_pairing
#print axioms raw_actual_inverse_pair
#print axioms raw_native_inclusion_smooth
#print axioms raw_native_inclusion_injective
#print axioms raw_native_projection
#print axioms raw_forward_smooth
#print axioms raw_inverse_smooth
#print axioms raw_original_topologies
#print axioms raw_inverse_ambient_smooth
#print axioms raw_quotient_metric_commutes
#print axioms raw_quotient_well_defined
#print axioms raw_constructed_local_retraction
#print axioms raw_zero_section
end CannasTheorem91IndependentGate
