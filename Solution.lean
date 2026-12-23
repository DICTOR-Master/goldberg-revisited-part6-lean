module

public import Mathlib
public import GoldbergRevisited.Statement
public import GoldbergRevisited.P6Halves
public import GoldbergRevisited.P6FaceData
public import GoldbergRevisited.P6Cuts

@[expose] public section

/-!
# Goldberg Revisited, Part VI: Goldberg's space-filling decahedra fill space (proofs)

Each theorem of `Challenge.lean`, stated word for word, proved from the library (`GoldbergRevisited/P6Bee0.lean`,
`GoldbergRevisited/P6Halves.lean` and the Part IV modules they import). The pieces of `Challenge.lean` are the library's
pieces, unfolded.
-/

namespace GoldbergRevisited

open Set

namespace Decahedra

theorem goldberg10II_fillsSpace :
    FillsSpace tenOfDiamonds := by
  exact _root_.GoldbergRevisited.tod_fillsSpace

theorem goldberg10II_faces :
    FaceData tenOfDiamonds 8 10 16 [(4, 2), (3, 8)] [(5, 4), (4, 0), (3, 4)] := by
  exact _root_.GoldbergRevisited.p6_10II_faces

theorem goldberg10XXV_fillsSpace :
    FillsSpace todLow := by
  exact _root_.GoldbergRevisited.todLow_fillsSpace

theorem goldberg10XIII_fillsSpace {n : Space} (hn : n ≠ 0) :
    FillsSpace (pencil ∩ {z | inner ℝ n z ≤ 0}) := by
  exact _root_.GoldbergRevisited.p6_pencilHalf hn

theorem goldberg10XX_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) :
    FillsSpace (trap12V ∩ {z | inner ℝ (!₂[a, 0, b] : Space) z ≤ 0}) := by
  exact _root_.GoldbergRevisited.p6_trapHalf hn

theorem goldberg10XXI_fillsSpace {a b u w L n₀ n₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L)
    (hn : ¬ (n₀ = 0 ∧ n₁ = 0)) :
    FillsSpace (cell12 a b u w L ∩ {z | inner ℝ (!₂[n₀, n₁, 0] : Space) z ≤ 0}) := by
  exact _root_.GoldbergRevisited.cell12Half_fillsSpace ha hb hu hw hL hn

theorem goldberg10XXII_fillsSpace {n : Space} (hn : n ≠ 0) :
    FillsSpace (truncOct ∩ {z | inner ℝ n z ≤ 0}) := by
  exact _root_.GoldbergRevisited.p6_toHalf hn

theorem goldberg10XVIII_fillsSpace :
    FillsSpace (truncOct ∩ p6XVIIIcone) := by
  exact _root_.GoldbergRevisited.p6_10XVIII_fillsSpace

theorem goldberg10XIX_fillsSpace (t : ℝ) :
    FillsSpace (truncOct ∩ p6XIXcone t) := by
  exact _root_.GoldbergRevisited.p6_10XIX_fillsSpace t

theorem goldberg10XV_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) :
    FillsSpace (doubleBee ∩ {z | inner ℝ (!₂[a, b, a + a - b] : Space) z ≤ 0}) := by
  have h := _root_.GoldbergRevisited.p6_beeHalfAxis hn
  rwa [two_mul] at h

theorem goldberg10XVI_fillsSpace :
    FillsSpace (doubleBee ∩ {z | inner ℝ (!₂[1, 1, 1] : Space) z ≤ 0}) := by
  exact _root_.GoldbergRevisited.p6_beeMirror

theorem goldberg12VI0_fillsSpace :
    FillsSpace reducedBee := by
  exact _root_.GoldbergRevisited.rbee_fillsSpace

theorem goldberg10XII_fillsSpace :
    FillsSpace (reducedBee ∩ {z | inner ℝ (!₂[1, 1, 1] : Space) z ≤ 0}) := by
  exact _root_.GoldbergRevisited.p6_10XII_fillsSpace

theorem goldberg10XIV_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) :
    FillsSpace (reducedBee ∩ {z | inner ℝ (!₂[a, b, a + a - b] : Space) z ≤ 0}) := by
  have h := _root_.GoldbergRevisited.p6_10XIV_fillsSpace hn
  rwa [two_mul] at h

theorem goldberg10X_printed :
    ¬ ∃ E, RowCounts [(5, 5), (4, 4), (3, 1)] [(4, 3), (3, 10)] 10 E := by
  exact _root_.GoldbergRevisited.p6_10X_printed

theorem goldberg10X_control :
    sidesSum [(4, 3), (3, 10)] = 2 * 21 ∧ countSum [(4, 3), (3, 10)] + 10 = 21 + 2 := by
  exact _root_.GoldbergRevisited.p6_10X_control

theorem goldberg10XXIV_printed :
    ¬ ∃ E, RowCounts [(7, 1), (6, 1), (5, 2), (4, 5), (3, 1)] [(3, 15)] 10 E := by
  exact _root_.GoldbergRevisited.p6_10XXIV_printed

theorem goldberg10XXIV_control :
    RowCounts [(7, 1), (6, 1), (5, 2), (4, 5), (3, 1)] [(4, 1), (3, 14)] 10 23 := by
  exact _root_.GoldbergRevisited.p6_10XXIV_control

theorem goldbergLH_printed :
    ¬ ∃ E, RowCounts [(8, 6), (7, 0), (6, 0), (5, 0), (4, 12), (3, 0)] [(4, 3), (3, 2)] 18 E := by
  exact _root_.GoldbergRevisited.p6_LH_printed

theorem goldbergLH_control :
    RowCounts [(8, 6), (7, 0), (6, 0), (5, 0), (4, 12), (3, 0)] [(3, 32)] 18 48 := by
  exact _root_.GoldbergRevisited.p6_LH_control

theorem goldberg10_rows_pass :
    RowCounts [(4, 2), (3, 8)] [(5, 1), (4, 6), (3, 1)] 10 16 ∧
    RowCounts [(4, 2), (3, 8)] [(5, 4), (4, 0), (3, 4)] 10 16 ∧
    RowCounts [(4, 4), (3, 6)] [(4, 7), (3, 2)] 10 17 ∧
    RowCounts [(4, 6), (3, 4)] [(5, 1), (4, 4), (3, 5)] 10 18 ∧
    RowCounts [(4, 6), (3, 4)] [(5, 2), (4, 2), (3, 6)] 10 18 ∧
    RowCounts [(5, 2), (4, 4), (3, 4)] [(4, 5), (3, 6)] 10 19 ∧
    RowCounts [(5, 2), (4, 4), (3, 4)] [(5, 1), (4, 3), (3, 7)] 10 19 ∧
    RowCounts [(5, 2), (4, 4), (3, 4)] [(5, 1), (4, 3), (3, 7)] 10 19 ∧
    RowCounts [(4, 10), (3, 0)] [(4, 4), (3, 8)] 10 20 ∧
    RowCounts [(5, 6), (4, 4), (3, 0)] [(4, 1), (3, 14)] 10 23 ∧
    RowCounts [(6, 1), (5, 0), (4, 3), (3, 6)] [(4, 6), (3, 4)] 10 18 ∧
    RowCounts [(6, 1), (5, 0), (4, 3), (3, 6)] [(4, 6), (3, 4)] 10 18 ∧
    RowCounts [(6, 1), (5, 0), (4, 5), (3, 4)] [(4, 5), (3, 6)] 10 19 ∧
    RowCounts [(6, 1), (5, 0), (4, 7), (3, 2)] [(4, 4), (3, 8)] 10 20 ∧
    RowCounts [(6, 1), (5, 0), (4, 9), (3, 0)] [(4, 3), (3, 10)] 10 21 ∧
    RowCounts [(6, 1), (5, 1), (4, 5), (3, 3)] [(4, 4), (3, 8)] 10 20 ∧
    RowCounts [(6, 1), (5, 6), (4, 3), (3, 0)] [(3, 16)] 10 24 ∧
    RowCounts [(6, 1), (5, 6), (4, 3), (3, 0)] [(3, 16)] 10 24 ∧
    RowCounts [(6, 2), (5, 2), (4, 6), (3, 0)] [(4, 1), (3, 14)] 10 23 ∧
    RowCounts [(6, 3), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 12)] 10 22 ∧
    RowCounts [(6, 3), (5, 2), (4, 5), (3, 0)] [(3, 16)] 10 24 ∧
    RowCounts [(7, 1), (6, 0), (5, 1), (4, 4), (3, 4)] [(4, 4), (3, 8)] 10 20 ∧
    RowCounts [(8, 1), (7, 0), (6, 0), (5, 0), (4, 5), (3, 4)] [(5, 2), (4, 0), (3, 10)] 10 20 ∧
    RowCounts [(8, 1), (7, 0), (6, 4), (5, 0), (4, 1), (3, 4)] [(3, 16)] 10 24 := by
  exact _root_.GoldbergRevisited.p6_rows_pass

theorem goldberg10XXV_faces :
    FaceData fd10XXV 12 10 20 [(8, 1), (7, 0), (6, 0), (5, 0), (4, 5), (3, 4)] [(5, 2), (4, 0), (3, 10)] := by
  exact _root_.GoldbergRevisited.p6_fd10XXV_faces

theorem goldberg10XIII_faces :
    FaceData fd10XIII 10 10 18 [(6, 1), (5, 0), (4, 3), (3, 6)] [(4, 6), (3, 4)] := by
  exact _root_.GoldbergRevisited.p6_fd10XIII_faces

theorem goldberg10XX_faces :
    FaceData fd10XX 15 10 23 [(6, 2), (5, 2), (4, 6), (3, 0)] [(4, 1), (3, 14)] := by
  exact _root_.GoldbergRevisited.p6_fd10XX_faces

theorem goldberg10XXI_faces :
    FaceData fd10XXI 14 10 22 [(6, 3), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 12)] := by
  exact _root_.GoldbergRevisited.p6_fd10XXI_faces

theorem goldberg10XXII_faces :
    FaceData fd10XXII 16 10 24 [(6, 3), (5, 2), (4, 5), (3, 0)] [(3, 16)] := by
  exact _root_.GoldbergRevisited.p6_fd10XXII_faces

theorem goldberg10XXVI_faces :
    FaceData fd10XXVI 16 10 24 [(8, 1), (7, 0), (6, 4), (5, 0), (4, 1), (3, 4)] [(3, 16)] := by
  exact _root_.GoldbergRevisited.p6_fd10XXVI_faces

theorem goldberg10XVIII_faces :
    FaceData fd10XVIII 16 10 24 [(6, 1), (5, 6), (4, 3), (3, 0)] [(3, 16)] := by
  exact _root_.GoldbergRevisited.p6_fd10XVIII_faces

theorem goldberg10XIX_faces :
    FaceData fd10XIX 16 10 24 [(6, 1), (5, 6), (4, 3), (3, 0)] [(3, 16)] := by
  exact _root_.GoldbergRevisited.p6_fd10XIX_faces

theorem goldberg10XV_faces :
    FaceData fd10XV 12 10 20 [(6, 1), (5, 0), (4, 7), (3, 2)] [(4, 4), (3, 8)] := by
  exact _root_.GoldbergRevisited.p6_fd10XV_faces

theorem goldberg10XVI_faces :
    FaceData fd10XVI 13 10 21 [(6, 1), (5, 0), (4, 9), (3, 0)] [(4, 3), (3, 10)] := by
  exact _root_.GoldbergRevisited.p6_fd10XVI_faces

theorem goldberg10XVII_faces :
    FaceData fd10XVII 12 10 20 [(6, 1), (5, 1), (4, 5), (3, 3)] [(4, 4), (3, 8)] := by
  exact _root_.GoldbergRevisited.p6_fd10XVII_faces

theorem goldberg10XII_faces :
    FaceData fd10XII 10 10 18 [(6, 1), (5, 0), (4, 3), (3, 6)] [(4, 6), (3, 4)] := by
  exact _root_.GoldbergRevisited.p6_fd10XII_faces

theorem goldberg10XIV_faces :
    FaceData fd10XIV 11 10 19 [(6, 1), (5, 0), (4, 5), (3, 4)] [(4, 5), (3, 6)] := by
  exact _root_.GoldbergRevisited.p6_fd10XIV_faces

theorem goldberg12VI0_faces :
    FaceData reducedBee 11 12 21 [(4, 6), (3, 6)] [(4, 9), (3, 2)] := by
  exact _root_.GoldbergRevisited.p6_reducedBee_faces

end Decahedra

end GoldbergRevisited
