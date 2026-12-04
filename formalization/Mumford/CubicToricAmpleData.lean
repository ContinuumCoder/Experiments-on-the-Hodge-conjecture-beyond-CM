import Mumford.CubicToricCharacterOverlap

/-! Integral support function and the nearest lattice point on each
non-ambient edge of the Newton chart fan. -/

namespace Mumford.Cubic.Toric

def ampleRayHeight : Fin 11 → ℤ := ![0,0,0,0,0,21,20,16,15,29,11]

def ampleVertexCharacter : Fin 29 → LatticeCharacter := ![
  ![0,6,5,1,3],
  ![0,9,5,1,0],
  ![0,6,8,1,0],
  ![0,6,5,4,0],
  ![1,6,5,1,1],
  ![1,7,5,1,0],
  ![1,6,6,1,0],
  ![1,6,5,2,0],
  ![10,0,0,0,1],
  ![11,0,0,0,0],
  ![10,0,1,0,0],
  ![10,0,0,1,0],
  ![9,1,0,0,1],
  ![9,2,0,0,0],
  ![8,2,1,0,0],
  ![9,1,0,1,0],
  ![3,5,4,0,1],
  ![3,6,4,0,0],
  ![3,5,5,0,0],
  ![5,4,3,0,0],
  ![0,0,0,0,21],
  ![0,1,0,0,19],
  ![0,5,4,0,7],
  ![0,20,0,0,0],
  ![0,12,4,0,0],
  ![0,0,21,0,0],
  ![0,5,11,0,0],
  ![0,0,0,21,0],
  ![0,1,0,19,0]]

def ampleEdgeVertex : Fin 29 → Fin 5 → Option (Fin 29 × Fin 22) := ![
  ![some (4,1),some (22,1),some (1,3),some (2,3),some (3,3)],
  ![some (5,1),some (0,3),some (24,1),some (2,3),some (3,3)],
  ![some (6,1),some (0,3),some (1,3),some (26,1),some (3,3)],
  ![some (7,1),some (0,3),some (1,3),some (2,3),some (28,5)],
  ![some (16,1),some (0,1),some (5,1),some (6,1),some (7,1)],
  ![some (17,1),some (4,1),some (1,1),some (6,1),some (7,1)],
  ![some (18,1),some (4,1),some (5,1),some (2,1),some (7,1)],
  ![some (19,2),some (4,1),some (5,1),some (6,1),some (3,1)],
  ![some (20,10),some (9,1),some (12,1),some (10,1),some (11,1)],
  ![some (8,1),none,some (13,2),some (10,1),some (11,1)],
  ![some (8,1),some (9,1),some (14,2),some (25,10),some (11,1)],
  ![some (8,1),some (9,1),some (15,1),some (10,1),some (27,10)],
  ![some (21,9),some (13,1),some (8,1),some (14,1),some (15,1)],
  ![some (12,1),some (23,9),some (9,2),some (14,1),some (15,1)],
  ![some (12,1),some (13,1),some (10,2),some (19,1),some (15,1)],
  ![some (12,1),some (13,1),some (11,1),some (14,1),some (28,9)],
  ![some (22,3),some (17,1),some (18,1),some (19,1),some (4,1)],
  ![some (16,1),some (24,3),some (18,1),some (19,1),some (5,1)],
  ![some (16,1),some (17,1),some (26,3),some (19,1),some (6,1)],
  ![some (16,1),some (17,1),some (18,1),some (14,1),some (7,2)],
  ![some (8,10),none,some (21,1),some (25,21),some (27,21)],
  ![some (12,9),some (23,19),some (20,1),some (22,4),some (28,19)],
  ![some (16,3),some (24,7),some (26,7),some (21,4),some (0,1)],
  ![some (13,9),some (21,19),none,some (24,4),some (28,19)],
  ![some (17,3),some (22,7),some (26,7),some (23,4),some (1,1)],
  ![some (10,10),some (20,21),none,some (26,5),some (27,21)],
  ![some (18,3),some (22,7),some (24,7),some (25,5),some (2,1)],
  ![some (11,10),some (20,21),none,some (28,1),some (25,21)],
  ![some (15,9),some (21,19),some (23,19),some (27,1),some (3,5)]]

end Mumford.Cubic.Toric
