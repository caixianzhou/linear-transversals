"""Optional accessibility pass on the two distributed XeTeX PDFs.
Usage: python3 add_unicode.py /path/to/poppler/cidToUnicode/Adobe-GB1
Requires pypdf. Only missing mappings in these two font families are supplied.
"""
import sys
from pathlib import Path
from pypdf import PdfReader, PdfWriter
from pypdf.generic import NameObject, DecodedStreamObject, ContentStream

root = Path(__file__).resolve().parent
chars = Path(sys.argv[1]).read_text().splitlines()
symbols = {0:'−',1:'·',18:'⊆',20:'≤',21:'≥',33:'→',49:'∞',50:'∈',54:'\u0338',
           55:'↦',82:'ℛ',91:'∪',92:'∩',102:'{',103:'}',106:'|',110:'∖'}

def cmap(mapping, width):
    data=['/CIDInit /ProcSet findresource begin','12 dict begin','begincmap',
          '/CMapName /Local-UTF16 def','/CMapType 2 def',
          '/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def',
          '1 begincodespacerange','<'+'0'*width+'> <'+'F'*width+'>','endcodespacerange']
    pairs=['<%s> <%s>' % (format(i,'0%dX'%width),s.encode('utf-16be').hex().upper())
           for i,s in sorted(mapping.items())]
    for start in range(0,len(pairs),90):
        part=pairs[start:start+90]
        data += [str(len(part))+' beginbfchar',*part,'endbfchar']
    data+=['endcmap','CMapName currentdict /CMap defineresource pop','end','end','']
    stream=DecodedStreamObject()
    stream.set_data('\n'.join(data).encode('ascii'))
    return stream.flate_encode()

for lang in ('en','zh'):
    doc=root/('linear-'+lang+'.pdf')
    orig=PdfReader(doc)
    used={}
    for page in orig.pages:
        fonts=page['/Resources']['/Font']
        font=None
        for args,op in ContentStream(page.get_contents(),orig).operations:
            if op==b'Tf':
                ft=fonts[args[0]]
                font=ft['/BaseFont'] if '/ToUnicode' not in ft else None
            if font and op in (b'TJ',b'Tj'):
                n=2 if 'Fandol' in font else 1
                for item in (args[0] if op==b'TJ' else args):
                    if hasattr(item,'original_bytes'):
                        part=item.original_bytes
                        assert len(part)%n==0
                        used.setdefault(font,set()).update(int.from_bytes(part[i:i+n],'big')
                            for i in range(0,len(part),n))
    pdf=PdfWriter(clone_from=orig)
    for page in pdf.pages:
        for ref in page['/Resources']['/Font'].values():
            ft=ref.get_object()
            name=ft['/BaseFont']
            if '/ToUnicode' in ft or name not in used:
                continue
            if 'Fandol' in name:
                assert ft['/DescendantFonts'][0].get_object()['/CIDSystemInfo']['/Ordering']=='GB1'
                mapping={i:chr(int(chars[i],16)) for i in used[name]}
                assert all(c not in ('\x00','\ufffd') for c in mapping.values())
                width=4
            elif 'CMSY10' in name:
                mapping={i:symbols[i] for i in used[name]}
                width=2
            else:
                continue
            ft[NameObject('/ToUnicode')]=pdf._add_object(cmap(mapping,width))
    if used:
        pdf.write(doc)
    out=PdfReader(doc)
    text='\n'.join(p.extract_text() for p in out.pages)
    for token in (['蔡恩哲','集合代数中零乘积的线性横截数上界','人工智能使用声明','参考文献'] if lang=='zh'
                  else ['Enzhe Cai','Linear transversal bounds','Declaration of AI use','References']):
        assert token in text, token
    assert len(orig.pages)==len(out.pages)
    assert all(p.get_contents().get_data()==q.get_contents().get_data() for p,q in zip(orig.pages,out.pages))
    print(lang, len(out.pages), 'pages, unchanged page drawing operators, checked searchable text')

