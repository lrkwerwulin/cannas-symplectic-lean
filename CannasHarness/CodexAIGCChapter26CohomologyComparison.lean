import CannasHarness.CodexAIGCChapter26AveragedEndpoint
import CannasHarness.CodexAIGCChapter26CEExact

/-! §26.2 PDF173:b006–007: comparison of the actual signed Chevalley
complex and the native real de Rham complex. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch26InvariantExtension
open Ch17TopFormLinearity Ch17HodgeOverlap

section Zero
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)

/-- In degree zero, the actual closed form is a constant in the intrinsic
no-argument scalar coordinate, and therefore left invariant. -/
theorem closedZeroForm_leftInvariant [ConnectedSpace G] (A : Form D G 0)
    (hA : A.IsSmooth) (hd : A.exteriorDerivative = 0) : A.LeftInvariant := by
  let f (x : G) : ℝ := A x Fin.elim0
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open f).mpr
    intro g
    let c := chartAt D g
    let y := c g
    have hg : g ∈ c.source := mem_chart_source D g
    have hy : y ∈ c.target := c.map_source hg
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp c.open_target y hy
    let V := Metric.ball y r
    let U := c.source ∩ c ⁻¹' V
    have hyV : y ∈ V := Metric.mem_ball_self hr
    have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
    let a := Form.inChart A g
    have hdiff (z : D) (hz : z ∈ V) : DifferentiableAt ℝ a z :=
      (((hA g) z (hsub hz)).contDiffAt (c.open_target.mem_nhds (hsub hz))).differentiableAt (by simp)
    have hzero (z : D) (hz : z ∈ V) : fderiv ℝ a z = 0 := by
      have h := realExteriorDerivative_inChart A hA g (hsub hz)
      rw [hd] at h
      have he : extDeriv a z = 0 := by
        unfold extDeriv
        unfold extDerivWithin at h
        rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds (hsub hz))] at h
        exact h.symm
      apply ContinuousLinearMap.ext
      intro w
      apply ContinuousAlternatingMap.ext
      intro v
      have hp := congrArg (fun B : D [⋀^Fin 1]→L[ℝ] ℝ => B (fun _ => w)) he
      change extDeriv a z (fun _ => w) = 0 at hp
      unfold extDeriv at hp
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply] at hp
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul] at hp
      have hv : (0 : Fin 1).removeNth (fun _ => w) = v := Subsingleton.elim _ _
      rw [hv] at hp
      exact hp
    have hconst (z : D) (hz : z ∈ V) : a z = a y :=
      (convex_ball y r).is_const_of_fderivWithin_eq_zero
        (fun w hw => (hdiff w hw).differentiableWithinAt)
        (fun w hw => by
          rw [(hdiff w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (Metric.isOpen_ball.uniqueDiffWithinAt hw),hzero w hw])
        hz hyV
    refine ⟨U,hU,⟨hg,hyV⟩,?_⟩
    intro x hx
    have he := congrArg (fun B : D [⋀^Fin 0]→L[ℝ] ℝ => B Fin.elim0) (hconst (c x) hx.2)
    have ha (p : G) (hp : p ∈ c.source) : a (c p) Fin.elim0 = f p := by
      change A (c.symm (c p)) (fun i => mfderiv ID ID c.symm (c p) (Fin.elim0 i)) = f p
      rw [c.left_inv hp]
      apply congrArg (A p)
      exact Subsingleton.elim _ _
    change a (c x) Fin.elim0 = a (c g) Fin.elim0 at he
    simpa only [ha x hx.1,ha g hg] using he
  intro g
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change A (g*p) (fun i => mfderiv ID ID (fun q : G => g*q) p (v i)) = A p v
  have h := hf.apply_eq_of_preconnectedSpace (g*p) p
  have h₁ : (fun i => mfderiv ID ID (fun q : G => g*q) p (v i)) = Fin.elim0 :=
    Subsingleton.elim _ _
  have h₂ : v = Fin.elim0 := Subsingleton.elim _ _
  rwa [h₁,h₂]
end Zero


section Native
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
local notation "CE" => Ch26ChevalleyCochain D
local notation "DR" => SmoothForms (E := D) (M := G)
local notation "δ" => invariantTransportDifferential (D := D) (G := G)
local notation "d" => (fun (_ : ℕ) => smoothExteriorDerivative (E := D) (M := G) rfl)
local notation "μH" => (Ch26CEH1.whiteheadCompactHaar (G := G))

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ D] in
def ceToDeRham (k : ℕ) : CE k →ₗ[ℝ] DR k where
  toFun a := ⟨extendLeftInvariant a,extendLeftInvariant_smooth a⟩
  map_add' a b := by apply Subtype.ext; funext p; ext v; rfl
  map_smul' r a := by apply Subtype.ext; funext p; ext v; rfl

omit [FiniteDimensional ℝ D] in
private theorem haarAverageForm_add_native {k : ℕ} (A B : Form D G k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    haarAverageForm (A+B) = haarAverageForm A + haarAverageForm B := by
  funext p
  let a : G → D [⋀^Fin k]→L[ℝ] ℝ := inverseTranslateCoeff A p
  let b : G → D [⋀^Fin k]→L[ℝ] ℝ := inverseTranslateCoeff B p
  have he : (fun g => inverseTranslateCoeff (A+B) p g) = fun g => a g + b g := by
    funext g
    ext v
    rfl
  change (∫ g, inverseTranslateCoeff (A+B) p g ∂μH) =
    (∫ g, a g ∂μH) + (∫ g, b g ∂μH)
  rw [he, integral_add (inverseTranslateCoeff_integrable A hA p)
    (inverseTranslateCoeff_integrable B hB p)]

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem haarAverageForm_smul_native {k : ℕ} (r : ℝ) (A : Form D G k) :
    haarAverageForm (r • A) = r • haarAverageForm A := by
  funext p
  let a : G → D [⋀^Fin k]→L[ℝ] ℝ := inverseTranslateCoeff A p
  have he : (fun g => inverseTranslateCoeff (r • A) p g) = fun g => r • a g := by
    funext g
    ext v
    rfl
  change (∫ g, inverseTranslateCoeff (r • A) p g ∂μH) = r • (∫ g, a g ∂μH)
  rw [he,integral_smul]

/-- The reverse cochain map is Haar averaging followed by literal evaluation
at the group identity. -/
def deRhamToCE (k : ℕ) : DR k →ₗ[ℝ] CE k where
  toFun A := haarAverageForm A.val 1
  map_add' A B := by
    change haarAverageForm (A.val + B.val) 1 = _
    rw [haarAverageForm_add_native A.val B.val A.property B.property]
    rfl
  map_smul' r A := by
    change haarAverageForm (r • A.val) 1 = _
    rw [haarAverageForm_smul_native]
    rfl

omit [FiniteDimensional ℝ D] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem ceToDeRham_commutes (k : ℕ) (a : CE k) :
    (ceToDeRham (D := D) (G := G) (k+1) (δ k a)).val =
      (ceToDeRham (D := D) (G := G) k a).val.exteriorDerivative :=
  extend_invariantTransportDifferential a

theorem deRhamToCE_commutes (k : ℕ) (A : DR k) :
    δ k (deRhamToCE k A) =
      deRhamToCE (k+1) (smoothExteriorDerivative rfl A) := by
  change δ k (haarAverageForm A.val 1) = haarAverageForm A.val.exteriorDerivative 1
  rw [invariantTransportDifferential_apply,
    extendLeftInvariant_eq_of_invariant _ (haarAverageForm_invariant A.val A.property),
    haarAverageForm_exteriorDerivative _ A.property]

omit [FiniteDimensional ℝ D] in
theorem deRhamToCE_ceToDeRham (k : ℕ) (a : CE k) :
    deRhamToCE k (ceToDeRham (D := D) (G := G) k a) = a := by
  change haarAverageForm (extendLeftInvariant a) (1 : G) = a
  rw [haarAverageForm_eq_of_invariant _ (extendLeftInvariant_invariant a),
    extendLeftInvariant_atUnit]

omit [FiniteDimensional ℝ D] in
theorem ceToDeRham_deRhamToCE (k : ℕ) (A : DR k) :
    (ceToDeRham (D := D) (G := G) k (deRhamToCE k A)).val = haarAverageForm A.val :=
  extendLeftInvariant_eq_of_invariant _ (haarAverageForm_invariant A.val A.property)
end Native


section Quotient
variable {C B : ℕ → Type*}
  [∀ k, AddCommGroup (C k)] [∀ k, Module ℝ (C k)]
  [∀ k, AddCommGroup (B k)] [∀ k, Module ℝ (B k)]

/-- Actual boundary submodule in the ambient cochains, with zero incoming
map in degree zero. -/
def degreeBoundaries (d : ∀ k, C k →ₗ[ℝ] C (k+1)) :
    ∀ k, Submodule ℝ (C k)
  | 0 => ⊥
  | k+1 => LinearMap.range (d k)

abbrev degreeCycles (d : ∀ k, C k →ₗ[ℝ] C (k+1)) (k : ℕ) :=
  LinearMap.ker (d k)

abbrev degreeCohomology (d : ∀ k, C k →ₗ[ℝ] C (k+1)) (k : ℕ) :=
  (degreeCycles d k) ⧸ ((degreeBoundaries d k).comap (degreeCycles d k).subtype)

variable (dC : ∀ k, C k →ₗ[ℝ] C (k+1)) (dB : ∀ k, B k →ₗ[ℝ] B (k+1))
  (f : ∀ k, C k →ₗ[ℝ] B k) (Hf : ∀ k a, dB k (f k a) = f (k+1) (dC k a))

private def mapCycles (k : ℕ) : (degreeCycles dC k) →ₗ[ℝ] (degreeCycles dB k) where
  toFun a := ⟨f k a.val, by
    change dB k (f k a.val) = 0
    rw [Hf k, LinearMap.mem_ker.mp a.property, map_zero]⟩
  map_add' a b := Subtype.ext (map_add (f k) _ _)
  map_smul' r a := Subtype.ext (map_smul (f k) _ _)

private theorem mapCycleBoundaries (k : ℕ) :
    (degreeBoundaries dC k).comap (degreeCycles dC k).subtype ≤
      ((degreeBoundaries dB k).comap (degreeCycles dB k).subtype).comap
        (mapCycles dC dB f Hf k) := by
  intro a ha
  change a.val ∈ degreeBoundaries dC k at ha
  change f k a.val ∈ degreeBoundaries dB k
  cases k with
  | zero =>
      have h : a.val = 0 := ha
      change f 0 a.val = 0
      rw [h,map_zero]
  | succ k =>
      obtain ⟨b,hb⟩ := ha
      refine ⟨f k b,?_⟩
      rw [Hf k,hb]

def inducedDegreeMap (k : ℕ) : degreeCohomology dC k →ₗ[ℝ] degreeCohomology dB k :=
  Submodule.mapQ _ _ (mapCycles dC dB f Hf k) (mapCycleBoundaries dC dB f Hf k)


variable (g : ∀ k, B k →ₗ[ℝ] C k) (Hg : ∀ k a, dC k (g k a) = g (k+1) (dB k a))

/-- Two genuine chain maps which are inverse on cycles modulo boundaries
induce an actual linear equivalence of the kernel/image quotients. -/
def degreeCohomologyEquivOf (k : ℕ)
    (hfg : ∀ a : degreeCycles dC k, g k (f k a.val) - a.val ∈ degreeBoundaries dC k)
    (hgf : ∀ a : degreeCycles dB k, f k (g k a.val) - a.val ∈ degreeBoundaries dB k) :
    degreeCohomology dC k ≃ₗ[ℝ] degreeCohomology dB k :=
  { inducedDegreeMap dC dB f Hf k with
    invFun := inducedDegreeMap dB dC g Hg k
    left_inv := by
      intro z
      obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective _ z
      change Submodule.Quotient.mk (mapCycles dB dC g Hg k (mapCycles dC dB f Hf k a)) =
        Submodule.Quotient.mk a
      exact (Submodule.Quotient.eq _).mpr (hfg a)
    right_inv := by
      intro z
      obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective _ z
      change Submodule.Quotient.mk (mapCycles dC dB f Hf k (mapCycles dB dC g Hg k a)) =
        Submodule.Quotient.mk a
      exact (Submodule.Quotient.eq _).mpr (hgf a) }
end Quotient


section Comparison
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "δ" => invariantTransportDifferential (D := D) (G := G)
local notation "DR" => SmoothForms (E := D) (M := G)
local notation "dy" => (fun (k : ℕ) =>
  smoothExteriorDerivative (E := D) (M := G) (n := k+1) (k := k) rfl)

omit [FiniteDimensional ℝ D] in
private theorem closed_of_native_exteriorDerivative_zero {k : ℕ} (A : Form D G k)
    (hA : A.IsSmooth) (hd : A.exteriorDerivative = 0) : A.IsClosed := by
  intro p y hy
  have h := realExteriorDerivative_inChart A hA p hy
  rw [hd] at h
  exact h.symm

omit [FiniteDimensional ℝ D] in
theorem ceDegreeBoundaries_le_cycles (k : ℕ) :
    degreeBoundaries δ k ≤ degreeCycles δ k := by
  cases k with
  | zero => exact bot_le
  | succ k => exact LinearMap.range_le_ker_iff.mpr (invariantTransportDifferential_square_zero k)

omit [FiniteDimensional ℝ D] in
theorem deRhamDegreeBoundaries_le_cycles (k : ℕ) :
    degreeBoundaries (C := fun k => ↥(DR k)) dy k ≤
      degreeCycles (C := fun k => ↥(DR k)) dy k := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    change LinearMap.range (dy k) ≤ LinearMap.ker (dy (k+1))
    rw [LinearMap.range_le_ker_iff]
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    change A.val.exteriorDerivative.exteriorDerivative = 0
    exact realExteriorDerivative_sq A.val A.property

abbrev actualCEDegreeCohomology (k : ℕ) :=
  degreeCohomology (C := Ch26ChevalleyCochain D)
    (actualChevalleyDifferential (D := D) (G := G)).d k

abbrev nativeDeRhamDegreeCohomology (k : ℕ) :=
  degreeCohomology (C := fun n => ↥(DR n)) dy k

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G]

/-- The difference between the average of a native closed cochain and
the original is an actual boundary, with no incoming boundary in degree zero. -/
theorem haarAverage_closed_cochain_difference_in_boundary (k : ℕ)
    (A : degreeCycles (C := fun n => ↥(DR n)) dy k) :
    ceToDeRham k (deRhamToCE k A.val) - A.val ∈
      degreeBoundaries (C := fun n => ↥(DR n)) dy k := by
  have hA : A.val.val.exteriorDerivative = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp A.property)
  cases k with
  | zero =>
    have hi := closedZeroForm_leftInvariant A.val.val A.val.property hA
    have he : ceToDeRham 0 (deRhamToCE 0 A.val) = A.val := by
      apply Subtype.ext
      rw [ceToDeRham_deRhamToCE,haarAverageForm_eq_of_invariant _ hi]
    have hz : (A.val : DR 0) - A.val = 0 := by
      apply Subtype.ext
      funext p
      ext v
      change A.val.val p v - A.val.val p v = 0
      exact sub_self _
    rw [he,hz]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨K,hK,hKd⟩ := exists_haarAverageForm_sub_exact A.val.val A.val.property
      (closed_of_native_exteriorDerivative_zero A.val.val A.val.property hA)
    refine ⟨⟨K,hK⟩,?_⟩
    apply Subtype.ext
    change K.exteriorDerivative = (ceToDeRham (k+1) (deRhamToCE (k+1) A.val)).val - A.val.val
    rw [ceToDeRham_deRhamToCE,hKd]

set_option maxHeartbeats 450000 in
/-- The actual signed Chevalley cohomology and native de Rham cohomology
are linearly isomorphic in every degree. -/
def actualChevalleyDeRhamCohomologyEquiv (k : ℕ) :
    actualCEDegreeCohomology (D := D) (G := G) k ≃ₗ[ℝ]
      nativeDeRhamDegreeCohomology (D := D) (G := G) k :=
  @degreeCohomologyEquivOf (Ch26ChevalleyCochain D) (fun n => ↥(DR n))
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
    δ dy (ceToDeRham (G := G))
    (fun n a => Subtype.ext (ceToDeRham_commutes (D := D) (G := G) n a).symm)
    (deRhamToCE (D := D) (G := G))
    (fun n a => deRhamToCE_commutes (D := D) (G := G) n a) k
    (fun a => by rw [deRhamToCE_ceToDeRham,sub_self]; exact Submodule.zero_mem _)
    (haarAverage_closed_cochain_difference_in_boundary (D := D) (G := G) k)

end Comparison

section Book
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G]

/-- Theorem 26.1 with the canonical Borel structure chosen internally, so
the public equivalence has only the standard compact connected Lie group
hypotheses (and the explicit real finite-dimensional manifold model). -/
def cannasTheorem26_1 (k : ℕ) :
    actualCEDegreeCohomology (D := D) (G := G) k ≃ₗ[ℝ]
      nativeDeRhamDegreeCohomology (D := D) (G := G) k := by
  letI : IsTopologicalGroup G := haarFormsTopGroup (D := D)
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  exact actualChevalleyDeRhamCohomologyEquiv k
end Book

#print axioms closedZeroForm_leftInvariant
#print axioms ceToDeRham_commutes
#print axioms deRhamToCE_commutes
#print axioms deRhamToCE_ceToDeRham
#print axioms ceToDeRham_deRhamToCE
#print axioms degreeCohomologyEquivOf
#print axioms ceDegreeBoundaries_le_cycles
#print axioms deRhamDegreeBoundaries_le_cycles
#print axioms haarAverage_closed_cochain_difference_in_boundary
#print axioms actualChevalleyDeRhamCohomologyEquiv
#print axioms cannasTheorem26_1
end CannasHarness.Smooth.Ch26InvariantExtension
