import CannasHarness.Chapter30ActualNativeRawMomentBand

/-! Actual comparison of TWO independently chosen raw moment bands in
the original ambient manifold. At the common clock, use the literal
first projection of the inverse second tube on the image of the first.
No quotient, flow, or time-compatible choice of a lift is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Filter Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

def bookNativeClockWiden {a d : ℝ} (h : a≤d) (t : BookNativeMomentClock a) :
    BookNativeMomentClock d :=
  ⟨(t:ℝ),⟨(neg_le_neg h).trans_lt t.2.1,t.2.2.trans_le h⟩⟩

theorem book_native_clock_widen_smooth {a d : ℝ} (h : a≤d) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (bookNativeClockWiden h) := by
  apply (ContMDiff.subtypeVal_comp_iff (BookNativeMomentClock d) _).mp
  exact contMDiff_subtype_val

variable {E F M Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  {μ : M→ℝ} {hμ : Continuous μ} {i : Z→M} {a b c : ℝ}
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZC" => 𝓘(ℝ,F×ℝ)
local notation "Clock" => BookNativeMomentClock
local notation "Band" => BookNativeRawMomentBand (E:=E) (F:=F) μ hμ

/-- Corestrict the first tube, at the common clock, to the actual
open target of the second tube using the true moment equality. -/
def bookNativeBandToOtherTarget (A : Band a i) (ha : c≤a) (hb : c≤b)
    (p : Z×Clock c) : bookNativeActualMomentBand μ hμ b :=
  ⟨A.map (p.1,bookNativeClockWiden ha p.2),by
    change μ (A.tube (p.1,bookNativeClockWiden ha p.2):M)∈Ioo (-b) b
    rw [A.clock]
    exact (bookNativeClockWiden hb p.2).2⟩

theorem book_native_band_to_other_target_smooth (A : Band a i) (ha : c≤a) (hb : c≤b) :
    ContMDiff IZC IE ∞ (bookNativeBandToOtherTarget A ha hb) := by
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  apply A.map_smooth.comp
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst.prodMk ((book_native_clock_widen_smooth ha).comp contMDiff_snd)

/-- This is defined by the ambient overlap, not by a chosen path
of abstract isomorphisms between the copies of the level. -/
def bookNativeBandTransition (A : Band a i) (B : Band b i) (ha : c≤a) (hb : c≤b)
    (p : Z×Clock c) : Z :=
  (B.tube.symm (bookNativeBandToOtherTarget A ha hb p)).1

theorem book_native_band_transition_smooth
    (A : Band a i) (B : Band b i) (ha : c≤a) (hb : c≤b) :
    ContMDiff IZC IF ∞ (bookNativeBandTransition A B ha hb) := by
  have hF : ContMDiff IZC IF ∞ (Prod.fst : Z×Clock b→Z) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  exact hF.comp (B.tube.symm.contMDiff.comp (book_native_band_to_other_target_smooth A ha hb))

/-- The reverse tube has exactly the same physical time coordinate. -/
theorem book_native_band_transition_clock
    (A : Band a i) (B : Band b i) (ha : c≤a) (hb : c≤b) (p : Z×Clock c) :
    (B.tube.symm (bookNativeBandToOtherTarget A ha hb p)).2=bookNativeClockWiden hb p.2 := by
  have h := B.clock (B.tube.symm (bookNativeBandToOtherTarget A ha hb p))
  rw [B.tube.apply_symm_apply] at h
  apply Subtype.ext
  change (B.tube.symm (bookNativeBandToOtherTarget A ha hb p)).2.val=p.2.val
  exact h.symm.trans (A.clock (p.1,bookNativeClockWiden ha p.2))

theorem book_native_band_transition_slice
    (A : Band a i) (B : Band b i) (ha : c≤a) (hb : c≤b) (p : Z×Clock c) :
    B.slice (bookNativeClockWiden hb p.2) (bookNativeBandTransition A B ha hb p)=
      A.slice (bookNativeClockWiden ha p.2) p.1 := by
  let q := B.tube.symm (bookNativeBandToOtherTarget A ha hb p)
  have he : (q.1,bookNativeClockWiden hb p.2)=q :=
    Prod.ext rfl (book_native_band_transition_clock A B ha hb p).symm
  change (B.tube (q.1,bookNativeClockWiden hb p.2):M)=_
  rw [he]
  exact congrArg Subtype.val (B.tube.apply_symm_apply (bookNativeBandToOtherTarget A ha hb p))

theorem BookNativeRawMomentBand.slice_injective (A : Band a i) (t : Clock a) :
    Injective (A.slice t) := by
  intro z w h
  exact congrArg Prod.fst (A.tube.injective (Subtype.ext h))

theorem book_native_band_transition_inverse
    (A : Band a i) (B : Band b i) (ha : c≤a) (hb : c≤b) (p : Z×Clock c) :
    bookNativeBandTransition B A hb ha (bookNativeBandTransition A B ha hb p,p.2)=p.1 := by
  apply A.slice_injective (bookNativeClockWiden ha p.2)
  exact (book_native_band_transition_slice B A hb ha (bookNativeBandTransition A B ha hb p,p.2)).trans
    (book_native_band_transition_slice A B ha hb p)

theorem book_native_band_transition_zero
    (A : Band a i) (B : Band b i) (ha : c≤a) (hb : c≤b) (hc : 0<c) (z : Z) :
    bookNativeBandTransition A B ha hb (z,bookNativeBandZero c hc)=z := by
  let t := bookNativeBandZero c hc
  apply B.slice_injective (bookNativeClockWiden hb t)
  have ha0 : bookNativeClockWiden ha t=bookNativeBandZero a A.positive := Subtype.ext rfl
  have hb0 : bookNativeClockWiden hb t=bookNativeBandZero b B.positive := Subtype.ext rfl
  calc
    _=A.slice (bookNativeClockWiden ha t) z :=
      book_native_band_transition_slice A B ha hb (z,t)
    _=i z := by rw [ha0]; exact A.zero z
    _=B.slice (bookNativeClockWiden hb t) z := by rw [hb0]; exact (B.zero z).symm

/-- There is a genuine diffeomorphism on each total level, with each
inverse the literal exchanged-band transition. -/
def bookNativeBandLevelDiffeomorph
    (A : Band a i) (B : Band b i) (ha : c≤a) (hb : c≤b) (t : Clock c) :
    Diffeomorph IF IF Z Z ∞ := by
  have ht : ContMDiff IF IZC ∞ (fun z : Z => (z,t)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  exact ⟨⟨fun z => bookNativeBandTransition A B ha hb (z,t),
    fun z => bookNativeBandTransition B A hb ha (z,t),
    fun z => book_native_band_transition_inverse A B ha hb (z,t),
    fun z => book_native_band_transition_inverse B A hb ha (z,t)⟩,
    (book_native_band_transition_smooth A B ha hb).comp ht,
    (book_native_band_transition_smooth B A hb ha).comp ht⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]

/-- The genuine equivariance of the native level transition follows
from equivariance of the two actual original ambient maps. -/
theorem book_native_band_transition_equivariant (A : Band a i) (B : Band b i)
    (ha : c≤a) (hb : c≤b) (φ : SmoothAction ℝ G F Z) (ψ : SmoothAction ℝ G E M)
    (hA : ∀ g (p : Z×Clock a),A.map (φ.action g p.1,p.2)=ψ.action g (A.map p))
    (hB : ∀ g (p : Z×Clock b),B.map (φ.action g p.1,p.2)=ψ.action g (B.map p))
    (g : G) (p : Z×Clock c) :
    bookNativeBandTransition A B ha hb (φ.action g p.1,p.2)=
      φ.action g (bookNativeBandTransition A B ha hb p) := by
  apply B.slice_injective (bookNativeClockWiden hb p.2)
  calc
    _=A.slice (bookNativeClockWiden ha p.2) (φ.action g p.1) :=
      book_native_band_transition_slice A B ha hb (φ.action g p.1,p.2)
    _=ψ.action g (A.slice (bookNativeClockWiden ha p.2) p.1) :=
      hA g (p.1,bookNativeClockWiden ha p.2)
    _=ψ.action g (B.slice (bookNativeClockWiden hb p.2) (bookNativeBandTransition A B ha hb p)) :=
      congrArg (ψ.action g) (book_native_band_transition_slice A B ha hb p).symm
    _=_ := (hB g (bookNativeBandTransition A B ha hb p,bookNativeClockWiden hb p.2)).symm

#print axioms book_native_band_to_other_target_smooth
#print axioms book_native_band_transition_smooth
#print axioms book_native_band_transition_clock
#print axioms book_native_band_transition_slice
#print axioms book_native_band_transition_inverse
#print axioms book_native_band_transition_zero
#print axioms bookNativeBandLevelDiffeomorph
#print axioms book_native_band_transition_equivariant
end CannasHarness.Smooth.Ch30NativeChern
