import CannasHarness.Chapter07RelativePencilTransport

/-! Reuse the exact checked relative transport theorem without assuming
that the original orbit is already a ClosedSubmanifold. A GENUINE empty
open submanifold serves ONLY as its parameter carrier. All nonempty
initial-domain, primitive, trajectory and ODE obligations remain real. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeMoserTransportCarrier
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16BanyagaPencil
open CannasHarness.Smooth.Ch07NativePencilOpen
open CannasHarness.Smooth.Ch07RelativeInverseContraction
open CannasHarness.Smooth.Ch07ActualRelativeMoserFlow
open CannasHarness.Smooth.Ch07RelativePencilTransport
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual empty open embedded submanifold, with native atlas and a
proper smooth inclusion. No geometric witness about an orbit is inserted. -/
def emptyNativeSubmanifold : ClosedSubmanifold E (⊥ : TopologicalSpace.Opens M) E M := {
  inclusion := Subtype.val
  closedEmbedding := by
    refine ⟨⟨contMDiff_subtype_val,?_⟩,Subtype.val_injective,?_⟩
    · intro x
      exact False.elim (show False from x.property)
    · intro K _
      have h : (Subtype.val : (⊥ : TopologicalSpace.Opens M) → M) ⁻¹' K = ∅ := by
        ext x
        exact False.elim (show False from x.property)
      rw [h]
      exact isCompact_empty }

variable [FiniteDimensional ℝ E]

/-- All genuinely nonempty transport data are preserved unchanged;
only the unrelated S-index is discharged using the real empty submanifold.
This is an exact supplier reuse, not a second cancellation proof. -/
def nativeTransportCarrier (w0 w1 : SymplecticForm E M)
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (alpha : Form E M 1) (hs : Form.IsSmoothOn alpha U)
    (hd : ∀ q∈U,alpha.exteriorDerivative q=(w1.form-w0.form) q)
    (phi : Isotopy E M)
    (hstay : ∀ t∈timeInterval,∀ q∈V,phi.atTime t q∈U)
    (hnd : ∀ t∈timeInterval,∀ q∈V,pointNondegenerate (pencil w0 w1 t) (phi.atTime t q))
    (heq : ∀ t∈timeInterval,∀ q∈V,
      mfderiv IR IE (fun s : ℝ ↦ phi.atTime s q) t (1 : ℝ)=moserField w0 w1 alpha t (phi.atTime t q)) :
    RelativeMoserFlowData (emptyNativeSubmanifold (E := E) (M := M)) w0 w1 := {
  formDomain := U,open_formDomain := hU
  primitive := alpha,primitive_smooth := hs,primitive_diff := hd
  primitive_zero := fun q ↦ False.elim (show False from q.property)
  initialDomain := V,open_initialDomain := hV
  contains_submanifold := by rintro _ ⟨q,_⟩; exact False.elim (show False from q.property)
  initialDomain_subset := hVU,isotopy := phi
  fixed_submanifold := fun q _ ↦ False.elim (show False from q.property)
  stays := hstay,original_nondegenerate := hnd,original_equation := heq }

/-- Actual full-tensor pullback constancy on the SAME supplied genuine
common initial domain follows by the independently checked 7.4 transport.
No full orbit/Delzant conclusion is smuggled into the empty carrier. -/
theorem native_pencil_transport (w0 w1 : SymplecticForm E M)
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (alpha : Form E M 1) (hs : Form.IsSmoothOn alpha U)
    (hd : ∀ q∈U,alpha.exteriorDerivative q=(w1.form-w0.form) q)
    (phi : Isotopy E M)
    (hstay : ∀ t∈timeInterval,∀ q∈V,phi.atTime t q∈U)
    (hnd : ∀ t∈timeInterval,∀ q∈V,pointNondegenerate (pencil w0 w1 t) (phi.atTime t q))
    (heq : ∀ t∈timeInterval,∀ q∈V,
      mfderiv IR IE (fun s : ℝ ↦ phi.atTime s q) t (1 : ℝ)=moserField w0 w1 alpha t (phi.atTime t q))
    (t : ℝ) (ht : t∈timeInterval) (q : M) (hq : q∈V) :
    Form.pullback (E := E) (F := E) (phi.atTime t) (pencil w0 w1 t) q = w0.form q :=
  actual_relative_pencil_transport emptyNativeSubmanifold w0 w1
    (nativeTransportCarrier w0 w1 U V hU hV hVU alpha hs hd phi hstay hnd heq) t ht q hq

end CannasHarness.Chapter28NativeMoserTransportCarrier
